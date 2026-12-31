(* BEC7_2422.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2422) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=1 d1=01101 *)
Lemma bec7_2422_00 : ~halts (TM_from_str "1RB0LE_1RC1RB_0RD0RF_1RE---_1RF1LG_1LG1RA_1RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LB_0LD0LF_1LE---_1LF1RG_1RG1LA_1LE1RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat B G [1] [1] [0;1;1;1;1] [0;1;1;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;1;1] [0;1;1;0;1] [1;1;0;1;1] (@nil Sym) [1] [1] B G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=1 d1=01101 *)
Lemma bec7_2422_01 : ~halts (TM_from_str "1RB0LE_1RC1RB_0RD0RG_1RE1LA_0RF1LD_1LD---_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LB_0LD0LG_1LE1RA_0LF1RD_1RD---_0RE1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat B D [1] [1] [0;1;1;1;1] [0;1;1;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;1;1] [0;1;1;0;1] [1;1;0;1;1] (@nil Sym) [1] [1] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=1 d1=01101 *)
Lemma bec7_2422_02 : ~halts (TM_from_str "1RB0LE_1RC1RB_0RD0RG_1RE1LA_0RF1LD_1LD---_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LB_0LD0LG_1LE1RA_0LF1RD_1RD---_1RD1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat B D [1] [1] [0;1;1;1;1] [0;1;1;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;1;1] [0;1;1;0;1] [1;1;0;1;1] (@nil Sym) [1] [1] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=01101 *)
Lemma bec7_2422_03 : ~halts (TM_from_str "1RB0LE_1RC1RB_0RD0RG_1RE1LA_1RF1LD_0LC---_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LB_0LD0LG_1LE1RA_1LF1RD_0RC---_1RD1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat B D [1] [1] [0;1;1;1;1] [0;1;1;0;1] [1;1;0;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=1 d1=01101 *)
Lemma bec7_2422_04 : ~halts (TM_from_str "1RB0LE_1RC1RB_0RD0RG_1RE1LA_1RF1LD_1LD---_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LB_0LD0LG_1LE1RA_1LF1RD_1RD---_0RE1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat B D [1] [1] [0;1;1;1;1] [0;1;1;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;1;1] [0;1;1;0;1] [1;1;0;1;1] (@nil Sym) [1] [1] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=01101 *)
Lemma bec7_2422_05 : ~halts (TM_from_str "1RB0LE_1RC1RB_0RD0RG_1RE1LA_1RF1LD_1LD---_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LB_0LD0LG_1LE1RA_1LF1RD_1RD---_1RD1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat B D [1] [1] [0;1;1;1;1] [0;1;1;0;1] [1;1;0;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2422_06 : ~halts (TM_from_str "1RB0LE_1RC1RB_1RD0RG_1LA0RC_0LA1LF_---1LA_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LB_1LD0LG_1RA0LC_0RA1RF_---1RA_1LD0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2422_07 : ~halts (TM_from_str "1RB0LE_1RC1RC_1RD0RF_1LA0RE_0LB0LF_0RG0LE_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LC_1LD0LF_1RA0LE_0RB0RF_0LG0RE_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=0010 *)
Lemma bec7_2422_08 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD---_1LA0RG_0LB1LF_0LB1RA_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_0LD---_1RA0LG_0RB1RF_0RB1LA_0RA0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C F [1] [1] [0;0;0;0] [0;0;1;0] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=0010 *)
Lemma bec7_2422_09 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD---_1LA0RG_0LB1LF_0LB1RA_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_0LD---_1RA0LG_0RB1RF_0RB1LA_0RA1LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C F [1] [1] [0;0;0;0] [0;0;1;0] [0;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;0;1;0] [1;1;1;1] [0;0;1] [1] [1] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2422_10 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD0RG_1LA0RF_0LA1RD_1LE1RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_0LD0LG_1RA0LF_0RA1LD_1RE1LF_0RB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat F A [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2422_13 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD1RG_1LA0RF_0LA1RD_1LE1RF_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_0LD1LG_1RA0LF_0RA1LD_1RE1LF_0RE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat F A [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2422_14 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD1RG_1LA0RF_0LA1RD_1LE1RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_0LD1LG_1RA0LF_0RA1LD_1RE1LF_0LD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat F A [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2422_15 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD1RG_1LA0RF_0LA1RD_1LE1RF_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_0LD1LG_1RA0LF_0RA1LD_1RE1LF_1RA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat F A [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=1011 *)
Lemma bec7_2422_16 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LB0RG_0LE0RE_1LE0LF_1RA1LF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_1RB0LG_0RE0LE_1RE0RF_1LA1RF_---0LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B F [0] [1] [1;1;0;0] [1;0;1;1] [1;0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [1;0;1;1] [0;1;1;1] [1;0;1;1] [0] [1] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1000 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2422_18 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD0RF_1RF0LE_0LA1LC_0LG1RB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD0LF_1LF0RE_0RA1RC_0RG1LB_0LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=0010 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2422_20 : ~halts (TM_from_str "1RB0LE_1RC1RF_0LD0RA_0LE1RE_1LA1LC_0RG---_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_0RD0LA_0RE1LE_1RA1RC_0LG---_0RA0LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C E [1] [0] [1;1;0] [1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0] [1;0;0] [1;0;1] [1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2422_21 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0LG_0RG1LA_0LF0LE_0RC1RA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD0RG_0LG1RA_0RF0RE_0LC1LA_---0LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2422_22 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RG_0LE0LD_1RE0RB_1LA1RF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD0LG_0RE0RD_1LE0LB_1RA1LF_0RA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=0 d1=00001 *)
Lemma bec7_2422_23 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD0RG_1RF0LA_1LD1LA_1RB0RD_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD0LG_1LF0RA_1RD1RA_1LB0LD_1LD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat G D [0] [1] [0;1;0;0;1] [0;0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;0;0;1] [0;0;0;0;1] [1;1;1;1;0] (@nil Sym) [0] [1] G D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2422_24 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD---_1LA0RG_1LD0LA_0RC0RD_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD---_1RA0LG_1RD0RA_0LC0LD_0RB0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
