(* SBC7_1685.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1685) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1685_00 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LD0LD_0LA0RE_1RF1LD_0RG---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1685_01 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LD0LE_---0LA_1RG0RF_1RE0RB_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1685_02 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LD0LE_0LA0LA_0RG0RF_1RE---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1685_03 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LD0LE_0LA0LA_1RF0RE_0RG---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1685_04 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LD1LE_---0LA_1RG0RF_0RB1RE_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1685_05 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LD1LE_0LA0LA_0RG0RF_---1RE_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1685_06 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LD1LE_0LA0LA_1RA0RF_1RC1RG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1685_07 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LD1LE_0RG0RC_0LA0RF_---1RA_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_1685_08 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LD1RE_0LA1LD_1RG0RF_0RC0RC_1RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1685_09 : ~halts (TM_from_str "1RB0LB_1RC0LE_0RD---_1LE0RG_0LF1RA_0RG1LD_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0RE_0LD---_1RE0LG_0RF1LA_0LG1RD_0RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1685_10 : ~halts (TM_from_str "1RB0LB_1RC0LE_0RD---_1LE0RG_0LF1RA_0RG1LD_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0RE_0LD---_1RE0LG_0RF1LA_0LG1RD_0RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1685_11 : ~halts (TM_from_str "1RB0LB_1RC0LE_0RD---_1LE0RG_0LF1RA_0RG1LD_0LB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0RE_0LD---_1RE0LG_0RF1LA_0LG1RD_0RB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1685_12 : ~halts (TM_from_str "1RB0LB_1RC0LE_0RD---_1LE0RG_0LF1RA_0RG1LD_0LB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0RE_0LD---_1RE0LG_0RF1LA_0LG1RD_0RB1LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1685_13 : ~halts (TM_from_str "1RB0LB_1RC0LE_0RD---_1LE0RG_0LF1RA_1RC1LD_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0RE_0LD---_1RE0LG_0RF1LA_1LC1RD_0RB0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1685_14 : ~halts (TM_from_str "1RB0LB_1RC0LE_0RD---_1LE0RG_0LF1RA_1RC1LD_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC0RE_0LD---_1RE0LG_0RF1LA_1LC1RD_0RB0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
