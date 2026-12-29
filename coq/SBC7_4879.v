(* SBC7_4879.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4879) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4879_00 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD0LE_1RA0LC_0RF1RC_1RF1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4879_01 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD0LG_---1LE_1RA1LF_1RC1RB_0RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_4879_02 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD0LG_---1LE_1RA1LF_1RC1RB_0RF0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_4879_03 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD1LG_1RA1RE_1RG0RF_1LE---_0RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_4879_04 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD1LG_1RA1RE_1RG1RF_0LC---_0RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4879_05 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD1RE_0RA0LD_0LF---_1RA0LG_1LF1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4879_06 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD1RE_0RA1RC_0LF---_1RA0LG_1LF1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4879_07 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD1RG_0RA0LE_0LF1RC_1RD1RC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4879_08 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD1RG_0RA0LE_1LF1RC_1RA0LE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4879_09 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD1RG_0RA0LE_1LF1RC_1RA0LE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4879_10 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD1RG_0RA0LE_1LF1RC_1RA1RD_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4879_11 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD1RG_0RA0LE_1LF1RE_1RA0LE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4879_12 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD1RG_0RA0LE_1LF1RE_1RA0LE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4879_13 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD1RG_0RA1LE_1RA0LF_1LE1RF_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4879_14 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD1RG_0RA1RE_1RA0LF_1LE1RF_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
