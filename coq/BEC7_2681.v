(* BEC7_2681.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2681) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2681_00 : ~halts (TM_from_str "1RB1LC_1LC1RG_1LD0LB_1RE1LF_1RF0RE_0RA0RC_1RD---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2681_01 : ~halts (TM_from_str "1RB1LC_1LC1RG_1RB1RD_0LB0RE_1LF1RE_0LF0RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LG_1LB1LD_0RB0LE_1RF1LE_0RF0LD_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat E F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2681_02 : ~halts (TM_from_str "1RB1LC_1LC1RG_1RC1RD_0LB0RE_1LF1RE_0LF0RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC1LG_1LC1LD_0RB0LE_1RF1LE_0RF0LD_1LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat E F [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;0] [1] [0] [0] E F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2681_04 : ~halts (TM_from_str "1RB1LC_1RC---_0LD0RG_0LA1LE_1RF0LE_1LD0RF_0LD0RB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] E F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2681_06 : ~halts (TM_from_str "1RB1LC_1RC---_0RD0RG_1LE0RC_1LF1RE_0LA0LE_0RA0LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat F G [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [0;1;1] [1;1] [1] [0] F G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2681_07 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0LB_0LE0RA_1RF0LF_1RG0LA_1RD0RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2681_08 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0RG_0RE0LD_1LC1LF_1RE1RF_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC---_1RD0LG_0LE0RD_1RC1RF_1LE1LF_0RA1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2681_09 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0RG_0RE0LD_1LC1LF_1RE1RF_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC---_1RD0LG_0LE0RD_1RC1RF_1LE1LF_0RG1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2681_11 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0RG_1RE0LD_1LA1LF_1RE1RF_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC---_1RD0LG_1LE0RD_1RA1RF_1LE1LF_0RA1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2681_12 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0RG_1RE0LD_1LA1LF_1RE1RF_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC---_1RD0LG_1LE0RD_1RA1RF_1LE1LF_0RG1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2681_13 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0RG_1RE0LD_1LA1RF_1LE1RE_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC---_1RD0LG_1LE0RD_1RA1LF_1RE1LE_0RA1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2681_14 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0RG_1RE0LD_1LA1RF_1LE1RE_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC---_1RD0LG_1LE0RD_1RA1LF_1RE1LE_0RG1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2681_15 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0RG_1RE0LD_1LA1RF_1RE0LE_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC---_1RD0LG_1LE0RD_1RA1LF_1LE0RE_0RA1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2681_16 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0RG_1RE0LD_1LA1RF_1RE0LE_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC---_1RD0LG_1LE0RD_1RA1LF_1LE0RE_0RG1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2681_17 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0RG_1RE0LD_1LA1RF_1RE1RE_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC---_1RD0LG_1LE0RD_1RA1LF_1LE1LE_0RA1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2681_18 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0RG_1RE0LD_1LA1RF_1RE1RE_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC---_1RD0LG_1LE0RD_1RA1LF_1LE1LE_0RG1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2681_19 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0RG_1RE0LD_1LA1RF_1RE1RF_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC---_1RD0LG_1LE0RD_1RA1LF_1LE1LF_0RA1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2681_20 : ~halts (TM_from_str "1RB1LC_1RC---_1LD0RG_1RE0LD_1LA1RF_1RE1RF_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC---_1RD0LG_1LE0RD_1RA1LF_1LE1LF_0RG1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2681_23 : ~halts (TM_from_str "1RB1LC_1RC0LC_1LA1RD_0RE0RB_1LG1RF_0LG0RF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC0RC_1RA1LD_0LE0LB_1RG1LF_0RG0LF_1LD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C C [1] [1] [1;0;0;1] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;0;1] [1;0;0;0] [0;1;1;1] [1] [1] [1] C C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
