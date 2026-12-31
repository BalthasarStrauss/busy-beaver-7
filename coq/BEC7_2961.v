(* BEC7_2961.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2961) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=1110 *)
Lemma bec7_2961_00 : ~halts (TM_from_str "1RB1RD_0RC0LD_1LD1RA_0LE0LB_1LB0RF_0RG---_1RE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RD_1RD1LA_0RE0RB_1RB0LF_0LG---_1LE1LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G E [0] [0] [1;0;1;0] [1;1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;1;0] [1;1;1;0] [0;1;1;0] [1;1] [0] [0] G E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2961_01 : ~halts (TM_from_str "1RB1RD_0RC0LF_1LD1RF_1LE0LG_1RB0LE_---1RA_0RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RF_1RD1LF_1RE0RG_1LB0RE_---1LA_0LE0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2961_02 : ~halts (TM_from_str "1RB1RD_0RC0LF_1LD1RF_1LE0RG_1RB0LE_---1RA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RF_1RD1LF_1RE0LG_1LB0RE_---1LA_0RC0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2961_03 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LD1LF_1LE0RG_0RC0LE_1RD---_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RG_1RD1RF_1RE0LG_0LC0RE_1LD---_1LC1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2961_04 : ~halts (TM_from_str "1RB1RD_0RC0LG_1LD1RG_1LE0RB_0LD0LF_1RB0LF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0RG_1RD1LG_1RE0LB_0RD0RF_1LB0RF_---1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=011 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2961_06 : ~halts (TM_from_str "1RB1RD_0RC0RD_1LA0RC_1LC0LE_0LG1LF_1LD0LF_---1RA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F C [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2961_07 : ~halts (TM_from_str "1RB1RD_0RC0RD_1LD0RA_0LE0RE_1LG1RF_1RE---_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0LD_1RD0LA_0RE0LE_1RG1LF_1LE---_0LC0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2961_08 : ~halts (TM_from_str "1RB1RD_0RC0RE_0LD0RA_0LE---_0LG1LF_0RB1LE_1RA0LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] E E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2961_09 : ~halts (TM_from_str "1RB1RD_0RC0RE_0LD0RA_0LE---_0LG1LF_0RB1LE_1RA0RD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] E E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2961_10 : ~halts (TM_from_str "1RB1RD_0RC0RG_0RD1LF_1LE1RD_0LF1RC_1RA0LE_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC0LG_0LD1RF_1RE1LD_0RF1LC_1LA0RE_1RE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2961_11 : ~halts (TM_from_str "1RB1RD_0RC1LA_1LD0LG_1LE1RF_0LF0LE_0RG1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1RA_1RD0RG_1RE1LF_0RF0RE_0LG1LA_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2961_12 : ~halts (TM_from_str "1RB1RD_0RC1LA_1LD0RC_1LE1RF_0LF0LE_0RG1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1RA_1RD0LC_1RE1LF_0RF0RE_0LG1LA_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2961_13 : ~halts (TM_from_str "1RB1RD_0RC1LA_1LD0RE_1LE1RF_0LF0LE_0RG1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1RA_1RD0LE_1RE1LF_0RF0RE_0LG1LA_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=111 *)
Lemma bec7_2961_14 : ~halts (TM_from_str "1RB1RD_0RC1RA_1LD1RF_1LD0LE_1LB0LE_1LG---_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1LA_1RD1LF_1RD0RE_1RB0RE_1RG---_0LB1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G E [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=111 *)
Lemma bec7_2961_15 : ~halts (TM_from_str "1RB1RD_0RC1RA_1LD1RF_1LD0LE_1LB0LE_1RG---_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1LA_1RD1LF_1RD0RE_1RB0RE_1LG---_0LB0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G E [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=111 *)
Lemma bec7_2961_16 : ~halts (TM_from_str "1RB1RD_0RC1RA_1LD1RF_1LD0LE_1LB0LE_1RG---_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1LA_1RD1LF_1RD0RE_1RB0RE_1LG---_0LB1LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G E [1] [0] [0;0;0] [1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;1] [1;1;1] [1;1;1] [1] [0] G E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=010 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2961_18 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD1RF_1LE0RG_1RB0LE_---1RA_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1LB_1RD1LF_1RE0LG_1LB0RE_---1LA_0RC0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
