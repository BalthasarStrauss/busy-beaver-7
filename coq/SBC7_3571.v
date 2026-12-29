(* SBC7_3571.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3571) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3571_00 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RE0LD_0RE1RF_1LF0RA_0RG---_1LG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_3571_01 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RF1LA_---0LA_1LC1RG_1RE0RF_0RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3571_02 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RF1LA_---1LE_0RF0RG_0LA1RE_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3571_03 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RF1LA_---1RE_0RF0RG_0LA1RE_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3571_04 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RF1LA_---1RE_0RF0RG_0LA1RE_0LF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0000 d1a=1 *)
Lemma sbc7_3571_05 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RF1LA_1RG1RA_0LF0RA_1LA0LF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1LF1RA_1LG1LA_0RF0LA_1RA0RF_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;0;0;0] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0000 d1a=1 *)
Lemma sbc7_3571_06 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RF1LA_1RG1RA_0RB0RA_1LA0LF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1LF1RA_1LG1LA_0LB0LA_1RA0RF_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;0;0;0] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3571_07 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RF1LA_1RG1RE_0RB1RC_---0LC_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3571_08 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RF1LD_0RA---_0LB0RG_1RG1LF_0RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3571_09 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RF1LD_0RA---_0LB0RG_1RG1LF_0RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3571_10 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RF1LD_0RA---_0LB0RG_1RG1LF_1LC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3571_11 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RF1LD_0RA---_0LB0RG_1RG1LF_1LG1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_3571_12 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RF1LD_0RA---_0LB0RG_1RG1LF_1RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=10 d1=11 d1a=11 *)
Lemma sbc7_3571_13 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RF1LD_0RA---_0LB0RG_1RG1LF_1RE1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3571_14 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RF1LD_1LE1RF_0LC1RG_0RD1LB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1LF1RD_1RE1LF_0RC1LG_0LD1RB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
