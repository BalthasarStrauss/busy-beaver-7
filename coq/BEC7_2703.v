(* BEC7_2703.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2703) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=0 d1=11 *)
Lemma bec7_2703_01 : ~halts (TM_from_str "1RB1LD_1RC0LE_0RD1RB_0LD1RE_1LB0RF_1RG---_1LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_0LD1LB_0RD1LE_1RB0LF_1LG---_1RA0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat G D [0] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;0] [1;1] [0] [0] G D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2703_03 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RE_1RC0LD_0RG1RF_1RB0RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA0LE_1LC0RD_0LG1LF_1LB0LA_0LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2703_04 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RE_1RC0LD_0RG1RF_1RB0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA0LE_1LC0RD_0LG1LF_1LB0LA_1LF---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2703_05 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RE_1RC0LD_0RG1RF_1RB1RC_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA0LE_1LC0RD_0LG1LF_1LB1LC_1LF---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2703_06 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RE_1RC0LD_1RG1RF_1RB0RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA0LE_1LC0RD_1LG1LF_1LB0LA_1RC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2703_07 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RE_1RC0LD_1RG1RF_1RB1RC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA0LE_1LC0RD_1LG1LF_1LB1LC_1RC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2703_08 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RF_---1LC_1LB1LE_0LG1RB_0RG0RF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2703_11 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RF_0LD1LA_0RF1RF_0RB1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA0LF_0RD1RA_0LF1LF_0LB1LG_0LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2703_12 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RF_0RB1LC_0LA1RA_0LD0RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA0LF_0LB1RC_0RA1LA_0RD0LG_---0RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C D [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [1] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2703_13 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RF_0RB1LC_0LA1RA_0LD1RG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA0LF_0LB1RC_0RA1LA_0RD1LG_---1LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C D [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [1] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2703_14 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RF_0RB1LC_0LA1RA_1RC0RG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA0LF_0LB1RC_0RA1LA_1LC0LG_---0RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C D [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [1] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2703_15 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RF_0RB1LC_0LA1RA_1RC1RG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA0LF_0LB1RC_0RA1LA_1LC1LG_---1LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C D [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [1] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2703_18 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RF_1RG1LC_---1RA_0LF0RG_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA0LF_1LG1RC_---1LA_0RF0LG_0LB0RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [1] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2703_19 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA0RG_0LD1LA_0RF1RF_0RB1RG_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA0LG_0RD1RA_0LF1LF_0LB1LG_---1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2703_21 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LA1LF_1RE0LD_1RC1RF_1RB0RG_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0RE_1RA1RF_1LE0RD_1LC1LF_1LB0LG_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2703_22 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD0RF_1LB0RC_1LD0LB_1LE0RG_1RA---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat B F [1] [0] [0;0;0] [1;0;0] [1;0;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2703_24 : ~halts (TM_from_str "1RB1LD_1RC0LF_0LA0RC_1LB1LE_0LB---_0RG1LF_1RF1LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
