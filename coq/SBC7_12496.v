(* SBC7_12496.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12496) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_12496_00 : ~halts (TM_from_str "1RB1RG_1RC0RC_0LD1RA_0RB1LE_0LA0LF_0RF1LE_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_12496_01 : ~halts (TM_from_str "1RB1RG_1RC0RC_0LD1RA_0RB1LE_0LA0LF_0RF1RC_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_12496_02 : ~halts (TM_from_str "1RB1RG_1RC0RC_0LD1RA_0RB1LE_0LA0LF_1RB1LE_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=1111 *)
Lemma sbc7_12496_03 : ~halts (TM_from_str "1RB1RG_1RC0RC_0LD1RA_0RB1LE_0LA0LF_1RB1RC_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12496_04 : ~halts (TM_from_str "1RB1RG_1RC0RC_0RD0RF_0LE0RA_1LF1RE_1RD0LE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12496_05 : ~halts (TM_from_str "1RB1RG_1RC0RC_0RD0RF_1RE0RA_1LF1LD_1RD0LE_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12496_06 : ~halts (TM_from_str "1RB1RG_1RC0RC_0RD1LE_0LE0RA_1RD0LF_1LE1RF_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12496_07 : ~halts (TM_from_str "1RB1RG_1RC0RC_0RD1LE_0LE0RA_1RD0LF_1LE1RF_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12496_08 : ~halts (TM_from_str "1RB1RG_1RC0RC_0RD1LE_0LE0RA_1RD0LF_1LE1RF_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12496_09 : ~halts (TM_from_str "1RB1RG_1RC0RC_0RD1LE_0LE0RA_1RD0LF_1LE1RF_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12496_10 : ~halts (TM_from_str "1RB1RG_1RC0RC_0RD1LE_0LE0RA_1RD0LF_1LE1RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12496_11 : ~halts (TM_from_str "1RB1RG_1RC0RC_0RD1LE_1LE1RF_0LF0RA_1RC0LC_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12496_12 : ~halts (TM_from_str "1RB1RG_1RC0RC_0RD1LF_0LE0RA_1LF---_1RD0LG_1LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12496_13 : ~halts (TM_from_str "1RB1RG_1RC0RC_0RD1LF_0LE0RA_1LF1RE_1RD0LE_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12496_14 : ~halts (TM_from_str "1RB1RG_1RC0RC_0RD1LF_0LE0RA_1LF1RE_1RD0LE_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
