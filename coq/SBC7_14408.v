(* SBC7_14408.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14408) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14408_00 : ~halts (TM_from_str "1RB0LG_1LC1LD_0LG1RD_1RE0LE_0LA0RF_0RB1LB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_0RG1LD_1LE0RE_0RA0LF_0LB1RB_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14408_01 : ~halts (TM_from_str "1RB0LG_1LC1LD_0LG1RD_1RF0LE_0LA0RF_0RB1RB_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_0RG1LD_1LF0RE_0RA0LF_0LB1LB_1RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14408_02 : ~halts (TM_from_str "1RB0LG_1LC1LD_0RA0LD_1LA1RE_---1RF_0LG1LA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_0LA0RD_1RA1LE_---1LF_0RG1RA_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14408_03 : ~halts (TM_from_str "1RB0LG_1LC1LD_0RA0LD_1LA1RE_---1RF_0LG1LA_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_0LA0RD_1RA1LE_---1LF_0RG1RA_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14408_04 : ~halts (TM_from_str "1RB0LG_1LC1LD_0RB0LD_1LA1RE_---0RF_1RB0RA_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_0LB0RD_1RA1LE_---0LF_1LB0LA_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14408_05 : ~halts (TM_from_str "1RB0LG_1LC1LD_0RB0LD_1LA1RE_0LF0RE_0RA---_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_0LB0RD_1RA1LE_0RF0LE_0LA---_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14408_06 : ~halts (TM_from_str "1RB0LG_1LC1LD_0RB0LD_1LA1RE_0LF0RE_0RA---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_0LB0RD_1RA1LE_0RF0LE_0LA---_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14408_07 : ~halts (TM_from_str "1RB0LG_1LC1LD_0RB0LD_1LA1RE_0LF0RE_0RA---_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_0LB0RD_1RA1LE_0RF0LE_0LA---_0RC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14408_08 : ~halts (TM_from_str "1RB0LG_1LC1LD_0RB0LD_1LA1RE_1LF0RE_1RA---_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_0LB0RD_1RA1LE_1RF0LE_1LA---_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14408_09 : ~halts (TM_from_str "1RB0LG_1LC1LD_0RB0RB_0LE0RD_1RA1LF_0LA0LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_0LB0LB_0RE0LD_1LA1RF_0RA0RC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14408_10 : ~halts (TM_from_str "1RB0LG_1LC1LD_0RB0RB_0LE0RD_1RA1LF_0LA1LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_0LB0LB_0RE0LD_1LA1RF_0RA1RC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14408_11 : ~halts (TM_from_str "1RB0LG_1LC1LD_0RC0RB_0LE0RD_1RA1LF_0LA0LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_0LC0LB_0RE0LD_1LA1RF_0RA0RC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14408_12 : ~halts (TM_from_str "1RB0LG_1LC1LD_0RC0RB_0LE0RD_1RA1LF_0LA0RC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_0LC0LB_0RE0LD_1LA1RF_0RA0LC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14408_13 : ~halts (TM_from_str "1RB0LG_1LC1LD_0RC0RB_0LE0RD_1RA1LF_0LA1LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_0LC0LB_0RE0LD_1LA1RF_0RA1RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14408_14 : ~halts (TM_from_str "1RB0LG_1LC1LD_0RD0RB_0LE0RD_1RA1LF_0LA1LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_0LD0LB_0RE0LD_1LA1RF_0RA1RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
