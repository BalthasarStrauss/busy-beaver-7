(* SBC7_14407.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14407) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14407_00 : ~halts (TM_from_str "1RB0LG_1LC1LC_1LF1RD_1LE0RD_0RC0LF_1LA---_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RC_1RF1LD_1RE0LD_0LC0RF_1RA---_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14407_01 : ~halts (TM_from_str "1RB0LG_1LC1LD_---0RB_0LE0RD_1RA1LF_0LA0RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_---0LB_0RE0LD_1LA1RF_0RA0LD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14407_02 : ~halts (TM_from_str "1RB0LG_1LC1LD_---0RB_0LE0RD_1RA1LF_0LA1LA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_---0LB_0RE0LD_1LA1RF_0RA1RA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14407_03 : ~halts (TM_from_str "1RB0LG_1LC1LD_---0RB_0LE0RD_1RA1LF_0LA1LD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_---0LB_0RE0LD_1LA1RF_0RA1RD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14407_04 : ~halts (TM_from_str "1RB0LG_1LC1LD_---0RB_0LE0RD_1RA1LF_0LA1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_---0LB_0RE0LD_1LA1RF_0RA1RG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14407_05 : ~halts (TM_from_str "1RB0LG_1LC1LD_---0RB_0LE0RD_1RA1LF_0LA1RB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_---0LB_0RE0LD_1LA1RF_0RA1LB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14407_06 : ~halts (TM_from_str "1RB0LG_1LC1LD_---0RB_0LE0RD_1RA1LF_0LA1RG_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_---0LB_0RE0LD_1LA1RF_0RA1LG_0RE1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14407_07 : ~halts (TM_from_str "1RB0LG_1LC1LD_---1RD_1RF0LE_0LA0RD_1LA1RB_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_---1LD_1LF0RE_0RA0LD_1RA1LB_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14407_08 : ~halts (TM_from_str "1RB0LG_1LC1LD_0LB1RD_1RF0LE_0LA0RD_1LA1RB_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_0RB1LD_1LF0RE_0RA0LD_1RA1LB_1LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14407_09 : ~halts (TM_from_str "1RB0LG_1LC1LD_0LD0RB_0LE0RD_1RA1LF_0LA0RD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_0RD0LB_0RE0LD_1LA1RF_0RA0LD_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14407_10 : ~halts (TM_from_str "1RB0LG_1LC1LD_0LD0RB_0LE0RD_1RA1LF_0LA1LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_0RD0LB_0RE0LD_1LA1RF_0RA1RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14407_11 : ~halts (TM_from_str "1RB0LG_1LC1LD_0LD0RB_0LE0RD_1RA1LF_0LA1LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_0RD0LB_0RE0LD_1LA1RF_0RA1RD_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14407_12 : ~halts (TM_from_str "1RB0LG_1LC1LD_0LD0RB_0LE0RD_1RA1LF_0LA1RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_0RD0LB_0RE0LD_1LA1RF_0RA1LB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14407_13 : ~halts (TM_from_str "1RB0LG_1LC1LD_0LE0RB_0LE0RD_1RA1LF_0LA1LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_0RE0LB_0RE0LD_1LA1RF_0RA1RC_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14407_14 : ~halts (TM_from_str "1RB0LG_1LC1LD_0LG1RD_1RE0LE_0LA0RF_0RB1LA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_0RG1LD_1LE0RE_0RA0LF_0LB1RA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B G E [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
