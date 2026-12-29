(* SBC7_7179.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7179) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_7179_00 : ~halts (TM_from_str "1RB1LA_1RC1RB_1LD0RF_1RA0LE_0LC0RE_0RB0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_7179_01 : ~halts (TM_from_str "1RB1LA_1RC1RB_1LD0RF_1RA0LE_0LC0RE_0RB0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_7179_02 : ~halts (TM_from_str "1RB1LA_1RC1RB_1LD0RF_1RA0LE_0LC0RE_0RB0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7179_03 : ~halts (TM_from_str "1RB1LA_1RC1RB_1LD0RF_1RA0LE_0LC1LD_0RB0RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7179_04 : ~halts (TM_from_str "1RB1LA_1RC1RB_1LD0RF_1RA0LE_0LC1LD_0RB0RG_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7179_05 : ~halts (TM_from_str "1RB1LA_1RC1RB_1RD0RG_1RE0LF_0LD1LA_1LC1LD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7179_06 : ~halts (TM_from_str "1RB1LA_1RC1RC_0RD0RB_1RE0LF_0RF0RC_0LG---_1LD1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7179_07 : ~halts (TM_from_str "1RB1LA_1RC1RC_0RD0RG_0RE0LE_1LF---_0LE1LA_0RC1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7179_08 : ~halts (TM_from_str "1RB1LA_1RC1RC_0RD0RG_0RE0LE_1LF---_0LE1RA_0RC1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7179_09 : ~halts (TM_from_str "1RB1LA_1RC1RC_0RD0RG_0RE0LE_1LF---_1LC1LA_0RC1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7179_10 : ~halts (TM_from_str "1RB1LA_1RC1RC_0RD0RG_0RE0LE_1LF---_1LC1RA_0RC1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7179_11 : ~halts (TM_from_str "1RB1LA_1RC1RC_1LD0RE_---0LE_1RG0LF_0RB0LG_1RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7179_12 : ~halts (TM_from_str "1RB1LA_1RC1RC_1LD0RG_---0LE_1RG0LF_0RE0LC_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7179_13 : ~halts (TM_from_str "1RB1LA_1RC1RC_1LD0RG_0LB0LE_1RF0LD_1RA---_1RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7179_14 : ~halts (TM_from_str "1RB1LA_1RC1RC_1RD0RB_1RE0LF_1LD0RG_0LE0LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
