(* SBC7_3035.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3035) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3035_00 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA1LE_1LC1RC_0RB0RF_1LC0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_3035_01 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA1LE_1LC1RC_0RB0RF_1LC0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=010011 d1a=01001 *)
Lemma sbc7_3035_02 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA1LE_1RB1LC_0RB0RF_1LC0RG_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;1] [1;0;0;1;0;0] [0;1;0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010001 d1=010011 d1a=01001 *)
Lemma sbc7_3035_03 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA1LE_1RB1LC_0RB0RF_1LC0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C B C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;0;1] [0;1;0;0;1;1] [1;0;0;1;0;0] [0;1;0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_3035_04 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA1RF_1LC0LE_0RB0RD_1RE0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_3035_05 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA1RF_1LC0LE_0RB0RG_1RE0RD_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_3035_06 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA1RF_1LC0LE_0RB0RG_1RE0RG_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_3035_07 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA1RF_1LC0LE_0RB1RG_1RE0RD_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_3035_08 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LA1RG_1LF0LE_0RB0RD_0LA1RE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3035_09 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LC0LA_1LA1LD_1RF1RG_0RA0RE_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3035_10 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LD---_0LB1LA_1RF1LE_1LE1RG_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_3035_11 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LD1RA_0LE1LC_1RF1LC_0RG---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_3035_12 : ~halts (TM_from_str "1RB0LD_1RC1RE_0LD1RA_0LE1LC_1RF1RC_0RG---_0RB0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3035_13 : ~halts (TM_from_str "1RB0LD_1RC1RE_0RD---_0LE1LA_1RF0LG_1LD1RF_0RC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC1LE_0LD---_0RE1RA_1LF0RG_1RD1LF_0LC0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_3035_14 : ~halts (TM_from_str "1RB0LD_1RC1RE_0RD0RB_1LE0RA_0LF---_1LG0LF_0LB0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.
