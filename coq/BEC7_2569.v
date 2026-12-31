(* BEC7_2569.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2569) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2569_00 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LC0LD_1RA1RB_0RF1RE_1LC1RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0RC0RD_1LA1LB_0LF1LE_1RC1LG_0RA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat F C [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;0] [1] [0] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2569_01 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LD0LC_0RE1LB_1RF0RG_0RB1RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0RD0RC_0LE1RB_1LF0LG_0LB1LA_0RA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2569_02 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LD0LC_0RE1LB_1RF1RG_0RB1RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0RD0RC_0LE1RB_1LF1LG_0LB1LA_1RC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2569_03 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LE1LD_1LC1RG_0RA0RF_1RD0RE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0RE1RD_1RC1LG_0LA0LF_1LD0LE_---0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A D [1] [1] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [1] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2569_04 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LE1LD_1LC1RG_0RA0RF_1RD1LE_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0RE1RD_1RC1LG_0LA0LF_1LD1RE_---0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A D [1] [1] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [1] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2569_05 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RD0LC_1LB1LA_1RF0LD_0RG0RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LD0RC_1RB1RA_1LF0RD_0LG0LF_1RC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2569_06 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RD0LD_1LE1RF_1RA1LC_0LC1RG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LD0RD_1RE1LF_1LA1RC_0RC1LG_0LC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2569_07 : ~halts (TM_from_str "1RB0RE_1LC1RA_0RE0LD_1RA0LC_0RF1LA_1LC1RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_0LE0RD_1LA0RC_0LF1RA_1RC1LG_---1LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2569_08 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LA0LD_1LB0LC_1LE0RF_0RB0RG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RA0RD_1RB0RC_1RE0LF_0LB0LG_---1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2569_09 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1RA1LC_0RF1RG_0LD1RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_1LA1RC_0LF1LG_0RD1LA_---0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2569_10 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1RA1LC_1RB1RF_1RA0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_1LA1RC_1LB1LF_1LA0LG_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=10 *)
Lemma bec7_2569_11 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1RE1LC_0RF0RB_0LC0RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_1LE1RC_0LF0LB_0RC0LG_---1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=1 d1=01 *)
Lemma bec7_2569_12 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD0LC_1RE1LC_0RF0RB_1RC0RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD0RC_1LE1RC_0LF0LB_1LC0LG_---1LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat A C [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [0] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2569_13 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD1LB_0RA---_0LG1LF_0LE1LF_0RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD1RB_0LA---_0RG1RF_0RE1RF_0LD0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A F [1] [1] [1;1] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2569_14 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LD1LB_0RA---_0LG1LF_0LE1LF_0RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1RD1RB_0LA---_0RG1RF_0RE1RF_0LD0LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A F [1] [1] [1;1] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1] [0;1] [1;1] [0;1] [1] [1] A F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2569_15 : ~halts (TM_from_str "1RB0RE_1LC1RA_1RB1LD_1LC1RG_1RF1RF_0RD0RF_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LA_1LB1RD_1RC1LG_1LF1LF_0LD0LF_---0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B D [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [1] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2569_16 : ~halts (TM_from_str "1RB0RE_1LC1RC_0RA0LD_1LA0RF_1RF0LF_0LC0RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LC_0LA0RD_1RA0LF_1LF0RF_0RC0LG_1LC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B D [1] [0] [0;0;0] [1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;0;0] [0;1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2569_18 : ~halts (TM_from_str "1RB0RE_1LC1RC_1LD0RC_1LA0RG_1LD0LF_1LG0LC_---1LE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2569_19 : ~halts (TM_from_str "1RB0RE_1LC1RC_1LD0RC_1LA1LD_1LD0LF_1LG0LC_---1LE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2569_20 : ~halts (TM_from_str "1RB0RE_1LC1RC_1RD0RC_0LE0RA_1LG0LF_1LA1RE_---1LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat F C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=0100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2569_22 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LA1LA_1LA0RD_1LC1LF_0LG---_0LE1LC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A D [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=0100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=10 *)
Lemma bec7_2569_24 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LG0LD_1LE1RB_1RA0RF_---0RB_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1LD_0RG0RD_1RE1LB_1LA0LF_---0LB_0RC1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B G [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.
