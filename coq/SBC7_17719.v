(* SBC7_17719.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17719) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17719_00 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD0RF_0LE1RD_1RA1LF_0LA1LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD0LF_0RE1LD_1LA1RF_0RA1RB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17719_01 : ~halts (TM_from_str "1RB0LD_0RC1LG_1LD1RB_0LE1RB_1RA1RF_0LB---_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1RG_1RD1LB_0RE1LB_1LA1LF_0RB---_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17719_02 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA0RF_1LE0LG_0LA1LE_1RB0LA_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RA0LF_1RE0RG_0RA1RE_1LB0RA_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17719_03 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LA0RF_1LE1LG_0LA1LE_1RB0LF_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RA0LF_1RE1RG_0RA1RE_1LB0RF_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E D [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17719_04 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD0LE_0LE0RF_0RA1LF_0LA0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD0RE_0RE0LF_0LA1RF_0RA0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17719_05 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD0LE_0LE1RB_0RA1LF_0LA0LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD0RE_0RE1LB_0LA1RF_0RA0RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17719_06 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD0LE_0LE1RB_0RA1LF_0LA1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD0RE_0RE1LB_0LA1RF_0RA1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17719_07 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD1RB_0LE0RF_0RA1LF_0LA1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD1LB_0RE0LF_0LA1RF_0RA1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17719_08 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD1RB_0LE0RF_0RG1LF_0LA0LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD1LB_0RE0LF_0LG1RF_0RA0RG_1LB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17719_09 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD1RB_0LE0RF_1RG1LF_0LA0LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD1LB_0RE0LF_1LG1RF_0RA0RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17719_10 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD1RB_0LE1RB_0RA1LF_0LA1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD1LB_0RE1LB_0LA1RF_0RA1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17719_11 : ~halts (TM_from_str "1RB0LD_0RC1RD_1LD1RB_0LE1RB_1RA1LF_0LA1LG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LD_1RD1LB_0RE1LB_1LA1RF_0RA1RG_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_17719_12 : ~halts (TM_from_str "1RB0LD_0RC1RE_0LD1RG_1LE0RA_0LA0RF_---1LD_1LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LE_0RD1LG_1RE0LA_0RA0LF_---1RD_1RG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17719_13 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1LE_1LB0LC_1LA0LF_0RE0RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1RE_1RB0RC_1RA0RF_0LE0LG_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C D [0] [0] [1;0;1] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17719_14 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RB_0LE---_1LG1LF_0LA0RC_1LF1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LB_0RE---_1RG1RF_0RA0LC_1RF1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
