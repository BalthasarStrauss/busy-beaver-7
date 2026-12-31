(* BEC7_2562.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2562) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2562_00 : ~halts (TM_from_str "1RB0RE_0RC0LB_1LD1RC_1LB1RA_1LD0RF_1RB0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RB_1RD1LC_1RB1LA_1RD0LF_1LB0LG_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2562_01 : ~halts (TM_from_str "1RB0RE_0RC0LD_0LC1RD_1RE1RA_1LF0RG_---1LG_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_0RC1LD_1LE1LA_1RF0LG_---1RG_1LB0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2562_02 : ~halts (TM_from_str "1RB0RE_0RC0LD_0LD1RD_1RE1RA_1LF0RG_---1LG_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_0RD1LD_1LE1LA_1RF0LG_---1RG_1LB0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2562_03 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD0LF_1LA0RE_1RF0LC_1RA1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD0RF_1RA0LE_1LF0RC_1LA1LG_0LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [1] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [1] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2562_04 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1LG_0LA0LE_1LF1RG_0LB---_0RE1LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B G [0] [1] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [0] [1] B G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2562_05 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RF_1LE1RA_1RB0LE_---1RG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD1LF_1RE1LA_1LB0RE_---1LG_0RD0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2562_06 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RF_1LE1RA_1RB0LE_---1RG_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD1LF_1RE1LA_1LB0RE_---1LG_1RB0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2562_07 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RF_1LE1RA_1RB0LE_---1RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD1LF_1RE1LA_1LB0RE_---1LG_1LB0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2562_08 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RF_1LE1RE_1RB0LE_---1RG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD1LF_1RE1LE_1LB0RE_---1LG_0RD0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2562_09 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RF_1LE1RE_1RB0LE_---1RG_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD1LF_1RE1LE_1LB0RE_---1LG_1RB0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2562_10 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RF_1LE1RE_1RB0LE_---1RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD1LF_1RE1LE_1LB0RE_---1LG_1LB0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2562_11 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RF_1LE1RG_1RB0LE_---1RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD1LF_1RE1LG_1LB0RE_---1LG_1LB0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2562_12 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RG_0LA0LE_1LF1LB_0LB---_0RE1LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B G [0] [1] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [0] [1] B G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2562_13 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1RG_0LA0LE_1LF1RG_0LB---_0RE1LA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B G [0] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=0001 *)
Lemma bec7_2562_14 : ~halts (TM_from_str "1RB0RE_0RC0LE_1LD0RF_1LE0LD_1LB0LD_1RA1RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RE_1RD0LF_1RE0RD_1RB0RD_1LA1LG_0LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F E [0] [1] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;0] (@nil Sym) [0] [1] F E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0011 *)
Lemma bec7_2562_15 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RB_1RA---_1LF0RF_1LG1RD_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD1LB_1LA---_1RF0LF_1RG1LD_1RB0RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A G [1] [0] [0;1;1;0] [0;0;1;1] [0;0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;1] [1;0;1;1] [0;0;1;1] [1] [0] A G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2562_16 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RF_1LD0LE_1RB0LE_---1RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD1LF_1RD0RE_1LB0RE_---1LG_1LB0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2562_17 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RF_1LE---_1RB0LE_---1RG_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD1LF_1RE---_1LB0RE_---1LG_1LB0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2562_18 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RF_1LE1RA_1RB0LE_---1RG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD1LF_1RE1LA_1LB0RE_---1LG_0RD0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2562_19 : ~halts (TM_from_str "1RB0RE_0RC0LF_1LD1RF_1LE1RE_1RB0LE_---1RG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RF_1RD1LF_1RE1LE_1LB0RE_---1LG_0RD0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2562_20 : ~halts (TM_from_str "1RB0RE_0RC0LG_0LD1RG_1RE1LF_1LD0RF_1RB0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RG_0RD1LG_1LE1RF_1RD0LF_1LB0RF_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2562_22 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD1RF_0RA0RD_1LF1RD_1LG0RC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RG_1RD1LF_0LA0LD_1RF1LD_1RG0LC_0RB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C B [0] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;0] [1;1] [0] [0] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2562_23 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD1RG_0RD1LE_1LF0RF_1RB0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0RG_1RD1LG_0LD1RE_1RF0LF_1LB0RF_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=111000 *)
Lemma bec7_2562_24 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LC1LD_0RE0LF_1RG1RA_0LD1RB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0LC0LA_1RC1RD_0LE0RF_1LG1LA_0RD1LB_0LC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A F [1] [0] [0;0;0;0;0;0] [1;1;1;0;0;0] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0;0;0] [1;1;1;0;0;0] [0;1;0;1;0;1] [1;1;1] [1] [0] A F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
