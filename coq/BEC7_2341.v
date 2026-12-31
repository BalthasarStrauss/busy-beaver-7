(* BEC7_2341.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2341) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2341_00 : ~halts (TM_from_str "1RB0LB_1RC1LD_1RD0RE_1LB1RA_1RB1RF_1RC0RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RD_1LD0LE_1RB1LA_1LB1LF_1LC0LG_---0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2341_01 : ~halts (TM_from_str "1RB0LB_1RC1LD_1RD0RE_1LB1RA_1RB1RF_1RC0RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RD_1LD0LE_1RB1LA_1LB1LF_1LC0LG_---0LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C D [1] [1] [0;0;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] [1] [1] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2341_02 : ~halts (TM_from_str "1RB0LB_1RC1LD_1RD0RE_1LB1RA_1RF1RF_1RC0RG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RD_1LD0LE_1RB1LA_1LF1LF_1LC0LG_---0LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C D [1] [1] [0;0;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] [1] [1] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2341_03 : ~halts (TM_from_str "1RB0LB_1RC1LD_1RD0RE_1LB1RA_1RF1RF_1RC0RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RD_1LD0LE_1RB1LA_1LF1LF_1LC0LG_---0LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C D [1] [1] [0;0;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] [1] [1] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2341_04 : ~halts (TM_from_str "1RB0LB_1RC1LD_1RD0RE_1LB1RA_1RG1RF_1RC0RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1LC1RD_1LD0LE_1RB1LA_1LG1LF_1LC0LF_0RE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C D [1] [1] [0;0;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] [1] [1] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2341_05 : ~halts (TM_from_str "1RB0LB_1RC1LE_0LD0RF_1RA1LD_1LB0RD_1RG0RC_1LF---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2341_06 : ~halts (TM_from_str "1RB0LB_1RC1LE_0LD0RF_1RA1LD_1LB0RD_1RG0RC_1RA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2341_07 : ~halts (TM_from_str "1RB0LB_1RC1LE_0LD0RF_1RA1LD_1LB1RA_1RG0RC_1LF---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2341_08 : ~halts (TM_from_str "1RB0LB_1RC1LE_0LD0RF_1RA1LD_1LB1RA_1RG0RC_1RA---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2341_09 : ~halts (TM_from_str "1RB0LB_1RC1LE_1LD0RG_---1LA_1LB1RF_1RE0LF_0LA0RC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B G [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0110 *)
Lemma bec7_2341_10 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0RE_0LA0RD_1LD0LF_0RB0LG_---0RC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D D [1] [0] [1;1;1;0] [0;1;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1;0] [0;1;1;0] [1;0;0;1] [0;1] [1] [0] D D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0110 *)
Lemma bec7_2341_11 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0RE_0LA0RD_1LD0LF_0RB0LG_---1LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D D [1] [0] [1;1;1;0] [0;1;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1;0] [0;1;1;0] [1;0;0;1] [0;1] [1] [0] D D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0110 *)
Lemma bec7_2341_12 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0RE_0LA0RD_1LD0LF_0RB0LG_---1RC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D D [1] [0] [1;1;1;0] [0;1;1;0] [1;0;0;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0110 *)
Lemma bec7_2341_13 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0RE_0LA0RD_1LD0LF_0RB1LG_---0RA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D D [1] [0] [1;1;1;0] [0;1;1;0] [1;0;0;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0110 *)
Lemma bec7_2341_14 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0RE_0LA0RD_1LD0LF_0RB1LG_---1RA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D D [1] [0] [1;1;1;0] [0;1;1;0] [1;0;0;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0110 *)
Lemma bec7_2341_15 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0RE_0LA0RD_1LD0RF_0LB0RG_0LE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D D [1] [0] [1;1;1;0] [0;1;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1;0] [0;1;1;0] [1;0;0;1] [0;1] [1] [0] D D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0011 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0011 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0110 *)
Lemma bec7_2341_18 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0RF_0LA0RD_1LD0LA_0RG1LE_0LE---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D D [1] [0] [1;1;1;0] [0;1;1;0] [1;0;0;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0110 *)
Lemma bec7_2341_19 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD0RF_0LA0RD_1LD0LA_0RG1RC_0LE---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D D [1] [0] [1;1;1;0] [0;1;1;0] [1;0;0;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0011 *)
Lemma bec7_2341_20 : ~halts (TM_from_str "1RB0LB_1RC1LF_1RD0RC_0LE0RB_1RE1LD_1LG---_1LD0LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G C [1] [0] [0;1;1;0] [0;0;1;1] [0;0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;1] [1;0;1;1] [0;0;1;1] [1] [0] G C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0011 *)
Lemma bec7_2341_21 : ~halts (TM_from_str "1RB0LB_1RC1LF_1RD0RC_0LE0RB_1RF1LD_1LG---_1LD0LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G C [1] [0] [0;1;1;0] [0;0;1;1] [0;0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;1] [1;0;1;1] [0;0;1;1] [1] [0] G C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2341_22 : ~halts (TM_from_str "1RB0LB_1RC1LF_1RD0RC_1RE0LA_0LA1LE_0LG1LC_0LD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2341_23 : ~halts (TM_from_str "1RB0LB_1RC1LF_1RD0RC_1RE0LA_0LA1LE_0LG1LC_1LC---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2341_24 : ~halts (TM_from_str "1RB0LB_1RC1LF_1RD0RC_1RE0RE_0LA1LE_0LG1LC_0LD---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
