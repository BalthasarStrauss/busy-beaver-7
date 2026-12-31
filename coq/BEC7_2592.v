(* BEC7_2592.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2592) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=010 *)
Lemma bec7_2592_04 : ~halts (TM_from_str "1RB0RF_1LC0RC_1RA0LD_0LE1LD_1RA0LF_0RA0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LC_1LA0RD_0RE1RD_1LA0RF_0LA0LG_0RE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A D [1] [1] [0;1;1] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1] [0;1;0] [0;1;1] [0;1] [1] [1] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=010 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2592_07 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RD0LC_0LE0RA_1RA1LB_0LG---_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LD_1LD0RC_0RE0LA_1LA1RB_0RG---_1LC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2592_08 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RD0LC_0LE0RA_1RA1LB_0LG---_1RF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LD_1LD0RC_0RE0LA_1LA1RB_0RG---_1LF1LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D C [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2592_09 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RD0LC_0LE0RA_1RA1LB_1LG---_1RG1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LD_1LD0RC_0RE0LA_1LA1RB_1RG---_1LG1LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2592_10 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RD0LC_0LE0RA_1RA1RF_0LG---_1RC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LD_1LD0RC_0RE0LA_1LA1LF_0RG---_1LC1RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2592_11 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RD0LC_0LE0RA_1RF1LB_0LG---_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LD_1LD0RC_0RE0LA_1LF1RB_0RG---_1LC1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2592_12 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RD0LC_0LE0RA_1RG1LB_1LE---_1RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LD_1LD0RC_0RE0LA_1LG1RB_1RE---_1LB1LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2592_13 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RD0LC_0LE0RF_0LF1LB_1RB1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LD_1LD0RC_0RE0LF_0RF1RB_1LB1LG_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2592_14 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RD0LC_0LE0RF_1RA1LB_1RB1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LD_1LD0RC_0RE0LF_1LA1RB_1LB1LG_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D C [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2592_15 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RD0LC_0LE0RF_1RF1LB_1RB1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LD_1LD0RC_0RE0LF_1LF1RB_1LB1LG_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2592_17 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RE0LD_0LE0LF_1RA1RA_0RG0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LD_1LE0RD_0RE0RF_1LA1LA_0LG0RD_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2592_18 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RE0LD_0LE0LF_1RD1RA_0RG0LD_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LD_1LE0RD_0RE0RF_1LD1LA_0LG0RD_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2592_21 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RD0LC_1LB1LA_0LG1RA_0RD0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_0LD0RC_1RB1RA_0RG1LA_0LD0LG_1LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2592_22 : ~halts (TM_from_str "1RB0RF_1LC0RE_0RF0LD_1RA0LC_0LD---_1RG1RF_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_0LF0RD_1LA0RC_0RD---_1LG1LF_1LA1RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2592_23 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LA0LD_1LB0LC_0LG0RA_0RB---_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_1RA0RD_1RB0RC_0RG0LA_0LB---_1LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2592_24 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LA0LD_1LB0LC_1LG0RA_0RB---_1RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LE_1RA0RD_1RB0RC_1RG0LA_0LB---_1LG1LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
