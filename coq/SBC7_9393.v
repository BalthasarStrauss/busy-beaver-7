(* SBC7_9393.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9393) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9393_00 : ~halts (TM_from_str "1RB1LE_0RC1LG_1RD1RF_0LE---_0LA1LE_0RG0LE_1RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9393_01 : ~halts (TM_from_str "1RB1LE_0RC1LG_1RD1RF_1RE0LA_0LA0LB_1RB0RB_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9393_02 : ~halts (TM_from_str "1RB1LE_0RC1RA_0RD0RB_1LE1RA_0LF1RG_0LA1LB_---0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9393_03 : ~halts (TM_from_str "1RB1LE_0RC1RA_1LD0RD_0LA0RB_0LF0LG_1LC1RC_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LA_1RD0LD_0RA0LB_0RF0RG_1RC1LC_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9393_04 : ~halts (TM_from_str "1RB1LE_0RC1RA_1LD0RD_0LA0RD_1LF0LG_1LC0RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LA_1RD0LD_0RA0LD_1RF0RG_1RC0LB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9393_05 : ~halts (TM_from_str "1RB1LE_0RC1RA_1LD0RD_0LA0RD_1LF0LG_1LC1RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LA_1RD0LD_0RA0LD_1RF0RG_1RC1LB_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9393_06 : ~halts (TM_from_str "1RB1LE_0RC1RA_1LD0RD_0LA1LB_1LF0LG_1LC0RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LA_1RD0LD_0RA1RB_1RF0RG_1RC0LB_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9393_07 : ~halts (TM_from_str "1RB1LE_0RC1RA_1LD0RD_0LA1LB_1LF0LG_1LC1RB_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LA_1RD0LD_0RA1RB_1RF0RG_1RC1LB_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_9393_08 : ~halts (TM_from_str "1RB1LE_0RC1RA_1LD0RD_1LA1RB_1LF0RD_0LA0LG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LA_1RD0LD_1RA1LB_1RF0LD_0RA0RG_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9393_09 : ~halts (TM_from_str "1RB1LE_0RC1RA_1LD0RF_0LA---_1LF0LG_0LA1RB_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0LC1LA_1RD0LF_0RA---_1RF0RG_0RA1LB_0LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9393_10 : ~halts (TM_from_str "1RB1LE_0RC1RA_1LD1RF_0LA---_0LA0RG_0RE0LB_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9393_11 : ~halts (TM_from_str "1RB1LE_0RC1RA_1LD1RF_0LA0LA_0LA1RD_0RG---_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9393_12 : ~halts (TM_from_str "1RB1LE_0RC1RA_1LD1RF_0LA0LE_0LA1RD_0RG---_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9393_13 : ~halts (TM_from_str "1RB1LE_0RC1RA_1LD1RF_0RA---_0LA0RG_0RE0LB_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9393_14 : ~halts (TM_from_str "1RB1LE_0RC1RA_1LD1RF_0RA0LA_0LA1RD_0RG---_1LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
