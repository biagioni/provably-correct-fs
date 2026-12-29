(* author: Edoardo Biagioni, 2026. *)

(* sap256.thy is a toy simple-as-possible file system with proof
   (theorems read_after_write_correct and read_after_other_writes_correct)
   that a file, once written, is always readable and always holds
   the same data until overwritten/deleted.

   The toy nature of this file system is in the sense that there
   are at exactly 256 files, each file has at most 255 bytes of data,
   and each file name is one byte/character between 0 and 255.
   Both read and write always succeed.

   The device must have 257 blocks of 256 bytes each.  Each file
   fits in the block corresponding to its name.  Block 256 is the
   directory.  Each byte in the directory block specifies the
   file length of the corresponding file.

   Since every one of the 256 possible file names always has a
   corresponding block, there is no real way to delete a file.  If
   file deletion is desired (see delete_file) files of length 0 may
   be considered either empty or deleted, as preferred.

   For example, if the directory block contains 1,0,3,7,0,0,...,
   (with all other bytes being zero), the file system has 3 files:
   a file named CHR 0x00 in block 0 with a 1-byte content,
   a file named CHR 0x02 in block 2 with a 3-byte content, and
   a file named CHR 0x03 in block 3 with a 7-byte content.

   Many of the proofs require the directory block is already 256
   bytes long before calling write_file.  This is guaranteed by
   init_fs and write_file, but there is no way for the proof to
   know that so it must be stated explicitly
 *)

theory sap256
  imports Main dev
begin

(* the directory is always in block number (bn) 256
   It is defined as a symbolic constant to distinguish
   it from the block size, which is also 256. *)
definition dir_bn :: nat where "dir_bn = 256"

(* not used, this code and proofs just explicitly
   apply dev to block index dir_bn *)
definition read_dir :: "dev \<Rightarrow> data_block" where
"read_dir dev = dev dir_bn"

(* The implementation of read_file is split across these three definitions
   A file that has been deleted or never written is empty. *)
definition read_file_bn_len :: "dev \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> data_block" where
"read_file_bn_len dev bn len = take len (dev bn)"

definition read_file_bn_dir :: "dev \<Rightarrow> nat \<Rightarrow> data_block \<Rightarrow> data_block" where
"read_file_bn_dir dev bn dir = read_file_bn_len dev bn (of_char (dir ! bn))"

definition read_file :: "dev \<Rightarrow> char \<Rightarrow> data_block" where
"read_file dev name = read_file_bn_dir dev (of_char name) (dev dir_bn)"

(* init_fs gives a device that, for any index, returns a
   block of 256 zeros.  Any subsequent write creates a
   new device with different contents at specific indices. *)
definition init_fs :: "dev" where "init_fs = initial_dev 256"

(* list[index := value] returns a new list where the
   index'd element of the list (0-based) is now value
   This is called list_update in List.thy *)
value "let l = [1::nat, 2, 3, 4, 5] in l[2:=77]"  (* test *)
definition list_replace :: "nat \<Rightarrow> char \<Rightarrow> data_block \<Rightarrow> data_block" where
"list_replace index value data = data[index := value]"

(* lemmas defining useful properties of list_replace *)
lemma list_replace_length :
"length (list_replace index value data) = length data"
  by (simp add: list_replace_def)

lemma list_replace_replaces :
"replaced = list_replace index value data \<and> index < length data \<Longrightarrow>
 replaced ! index = value"
  using list_replace_def
  by simp

lemma list_replace_unchanged :
"replaced = list_replace index value data \<and> index < length data \<Longrightarrow>
 (\<forall> i < length data . i \<noteq> index \<Longrightarrow> replaced ! i = data ! i)"
  using list_replace_def
  by blast

(* the definition of list_replace: the list element at index
   has the given value, everything else is the same as data *)
lemma list_replace_works :
"replaced = list_replace index value data \<and> index < length data \<Longrightarrow>
  \<forall> i < length data . if i = index then replaced ! i = value
                                   else replaced ! i = data ! i"
  using list_replace_def
  by simp

(* extend the data with 0s or truncate it as needed to give 256 bytes total.
   Ensures that all blocks written are exactly 256 bytes long *)
definition exactly256 :: "data_block \<Rightarrow> data_block" where
"exactly256 data =
  (if length data < 256 then data @ (init_block (256 - length data))
   else take 256 data)"

lemma exactly256_length :
"length (exactly256 data) = 256"
  using exactly256_def init_block_size
  apply (induct data)
  by auto

(* same as list_replace, with the result always being 256 bytes long *)
definition list_replace_exactly256 :: "nat \<Rightarrow> char \<Rightarrow> data_block \<Rightarrow> data_block" where
"list_replace_exactly256 index value data =
  exactly256 (data [index := value])"

lemma list_replace_exactly256_length :
"length (list_replace_exactly256 index val data) = 256"
  using list_replace_exactly256_def exactly256_length
  by simp

lemma list_replace_exactly256_same :
"length data = 256 \<Longrightarrow> list_replace_exactly256 index (data ! index) data = data"
  using list_replace_exactly256_def exactly256_def
  by simp

lemma list_replace_exactly256_works :
"length data = 256 \<and>
 replaced = list_replace_exactly256 index value data \<Longrightarrow>
  \<forall> i < 256 . replaced ! i = (if i = index then value else data ! i)"
  using list_replace_exactly256_def list_replace_exactly256_same
  by auto

(* if data does not have length 256, it would have been nice to
   prove that the first (length data) bytes are the same in
   the result, except of course for the one at index
lemma list_replace_exactly256_works2 :
"replaced = list_replace_exactly256 index val data \<Longrightarrow>
  \<forall> i < length data . replaced ! i = (if i = index then val else data ! i)"
  using list_replace_exactly256_def list_replace_exactly256_same
        list_replace_exactly256_works
  apply (induct data arbitrary: index val)
   apply(simp)
  apply(auto)
*)

(* write_file uses write_file255 and write_dir *)
definition write_file255 :: "dev \<Rightarrow> nat \<Rightarrow> data_block \<Rightarrow> dev" where
"write_file255 dev name data =
  write_block dev name (exactly256 data)"

(* after writing the data, the data is on the device *)
lemma read_write_file255 :
"(write_file255 dev name data) name = exactly256 data"
  by (simp add: write_file255_def)

(* replace the byte in the directory, at the position
   represented by bn, with the length of the data *)
definition write_dir :: "dev \<Rightarrow> char \<Rightarrow> char \<Rightarrow> dev" where
"write_dir dev bn data_len =
  write_block dev dir_bn
              (list_replace_exactly256 (of_char bn) data_len (dev dir_bn))"

(* the specification of write_dir *)
lemma write_dir_replaces_bn :
"new_dir = (write_dir dev bn data_len) dir_bn \<and>
 old_dir = dev dir_bn \<and> length old_dir = 256 \<Longrightarrow>
  \<forall> i < 256 . new_dir ! i = (if i = of_char bn then data_len else old_dir ! i)"
  using write_dir_def list_replace_exactly256_works
  by auto

(* writing a file just writes both the directory and the data *)
definition write_file :: "dev \<Rightarrow> char \<Rightarrow> data_block \<Rightarrow> dev" where
"write_file dev name data =
 write_dir (write_file255 dev (of_char name) data) name (char_of (length data))"

(* write_one can be used with fold to write to a device all the
   (name, data) pairs in a list, returning the final device with
   all the files written.
   The names do not have to be unique: later writes overwrite
   earlier files with the same name. *)
definition write_one :: "dev \<Rightarrow> char * data_block \<Rightarrow> dev" where
"write_one dev file = (let (name, data) = file in write_file dev name data)"

(* the final contents of the file with name CHR 0x0 is the string ''final'' *) 
value "let files = [(CHR 0x0, ''initial''), (CHR 0x1, ''hello world''), (CHR 0x0, ''final'')] in
       let dev = foldl write_one init_fs files in
       (read_file dev CHR 0x0, read_file dev CHR 0x1, read_file dev CHR 0x2)"

(* after write_file the directory has length 256 *)
lemma dir_length_after_write :
"length ((write_file dev name data) dir_bn) = 256"
  by (simp add: list_replace_exactly256_length write_dir_def write_file_def)

(* the new value in the directory is the length of the data *)
lemma dir_after_write_new_correct :
"length data < 256 \<and> dir_before = dev dir_bn \<and> length dir_before = 256 \<and>
 dev_after = write_file dev name data \<and> index = of_char name \<Longrightarrow>
  of_char ((dev_after dir_bn) ! index) = length data"
  using dir_length_after_write exactly256_length
        write_block_def write_dir_replaces_bn
        write_file255_def write_file_def
  by force

(* all the other values in the directory are unchanged *)
lemma dir_after_write_others_same :
"length data < 256 \<and> dir_before = dev dir_bn \<and> length dir_before = 256 \<and>
 dir_after = (write_file dev name data) dir_bn \<Longrightarrow>
 (\<forall> i < 256 . (i \<noteq> (of_char name) \<longrightarrow> (dir_after ! i) = (dir_before ! i)))"
  using dir_length_after_write exactly256_length
        write_block_def write_dir_replaces_bn
        write_file_def write_file255_def write_dir_def
  by (smt (verit) dir_bn_def linorder_not_less nat_of_char_less_256 nle_le)

lemma dir_after_write_correct :
"length data < 256 \<and> dir_before = dev dir_bn \<and>
 length dir_before = 256 \<and> dev_after = write_file dev name data \<and>
 index = of_char name \<Longrightarrow>
 (\<forall> i < 256 .
    ((dev_after dir_bn) ! i) = (if i = index then char_of (length data)
                                             else dir_before ! i))"
  using dir_after_write_new_correct dir_after_write_others_same
  by (metis char_of_char)

lemma file_after_write_correct :
"length data < 256 \<and> length (dev dir_bn) = 256 \<Longrightarrow>
 (take (length data) ((write_file dev name data) (of_char name))) = data"
  using write_file_def write_dir_def write_file255_def write_block_def
  by (metis append_eq_conv_conj dir_bn_def exactly256_def
      linorder_not_less nat_of_char_less_256 nle_le)

theorem read_after_write_correct :
"length data < 256 \<and> length (dev dir_bn) = 256 \<Longrightarrow>
  read_file (write_file dev name data) name = data"
  using dir_after_write_correct file_after_write_correct
        read_file_bn_dir_def read_file_bn_len_def read_file_def
  by force

lemma read_after_other_write_correct :
"length (dev dir_bn) = 256 \<and> fname \<noteq> name \<Longrightarrow>
 read_file (write_file dev fname data) name = read_file dev name"
  using dir_bn_def read_file_def read_file_bn_dir_def read_file_bn_len_def
        write_file_def write_dir_def write_file255_def
  by (smt (verit) char_of_char nat_neq_iff nat_of_char_less_256
      write_block_def write_dir_replaces_bn)

(* foldl writes the files in the list from the
   first to the last, i.e. from left to right *)
theorem read_after_other_writes_correct :
"length (dev dir_bn) = 256 \<and>
 (\<forall> (fname, data) \<in> set files . fname \<noteq> name) \<Longrightarrow>
  read_file (foldl write_one dev files) name = read_file dev name"
  using write_one_def write_file_def read_file_def
        dir_length_after_write dir_after_write_new_correct
        dir_after_write_others_same
        read_after_write_correct read_after_other_write_correct
proof (induct files arbitrary: name dev)
  case Nil
  then show ?case
    by simp
next
  case (Cons a files)
  then show ?case
    by auto
qed
(* same as the explicit proof above:
  apply(induct files arbitrary: name dev)
   apply(simp)
  apply(auto)
  done
*)

(* an empty file is the same as a deleted file, so to
   delete a file, just write empty contents to it. *)
definition delete_file :: "dev \<Rightarrow> char \<Rightarrow> dev" where
"delete_file dev name = write_file dev name []"

end
