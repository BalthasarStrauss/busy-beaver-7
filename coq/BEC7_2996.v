(* BEC7_2996.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2996) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2996_00 : ~halts (TM_from_str "1RB1RF_0LC0RB_1RA1RD_1LE---_1RD0LF_0RG0LE_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LB_1LA1LD_1RE---_1LD0RF_0LG0RE_1LA0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2996_01 : ~halts (TM_from_str "1RB1RF_0LC0RB_1RA1RD_1LE0RG_1RB0LF_0RC0LE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LB_1LA1LD_1RE0LG_1LB0RF_0LC0RE_1RA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B E [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2996_02 : ~halts (TM_from_str "1RB1RF_0LC0RB_1RA1RD_1LE0RG_1RB0LF_0RC0LE_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LB_1LA1LD_1RE0LG_1LB0RF_0LC0RE_1RE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2996_03 : ~halts (TM_from_str "1RB1RF_0LC0RB_1RA1RD_1LE0RG_1RD0LF_0RC0LE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LB_1LA1LD_1RE0LG_1LD0RF_0LC0RE_1RA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2996_04 : ~halts (TM_from_str "1RB1RF_0LC0RB_1RA1RD_1LE1RG_1RB0LF_0RC0LE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LB_1LA1LD_1RE1LG_1LB0RF_0LC0RE_1RF---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2996_05 : ~halts (TM_from_str "1RB1RF_0LC0RB_1RA1RD_1LE1RG_1RD0LF_0RC0LE_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LB_1LA1LD_1RE1LG_1LD0RF_0LC0RE_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2996_06 : ~halts (TM_from_str "1RB1RF_0LC0RB_1RA1RD_1LE1RG_1RD0LF_0RC0LE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LB_1LA1LD_1RE1LG_1LD0RF_0LC0RE_1RF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2996_08 : ~halts (TM_from_str "1RB1RF_0LC0RB_1RF1LD_1LE0LG_1LB1LA_0RE0LC_---1LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D B [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] D B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=100 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2996_12 : ~halts (TM_from_str "1RB1RF_0LC0RD_---1LD_1LE0RA_0RA0LE_1RG1LF_1RE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LD_---1RD_1RE0LA_0LA0RE_1LG1RF_1LE1LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G E [1] [0] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1] [0] G E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2996_13 : ~halts (TM_from_str "1RB1RF_0LC0RD_1RD0RD_1RE1RA_1LA0RB_---1LG_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LD_1LD0LD_1LE1LA_1RA0LB_---1RG_1RE0RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E G [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] E G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2996_14 : ~halts (TM_from_str "1RB1RF_0LC0RE_0RD0LC_1LE1RA_1LC1RG_0RE---_1RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0RC0LE_0LD0RC_1RE1LA_1RC1LG_0LE---_1LE1RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=2 qL=0 d1=010 *)
Lemma bec7_2996_16 : ~halts (TM_from_str "1RB1RF_0LC0RE_1LE0RD_1LB---_1RA0LB_0LB1RG_0LC0RC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat C A [0] [1] [0;1;1] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1] [0;1;0] [0;1;0] [0;1] [0] [1] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2996_17 : ~halts (TM_from_str "1RB1RF_0LC0RE_1LG0LD_1LE1RC_1RA0RC_1RB0RF_---1LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=0 d1=110 *)
Lemma bec7_2996_18 : ~halts (TM_from_str "1RB1RF_0LC0RF_1LE1LD_1LC0LB_1RA1RA_0RA0LG_---0LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C A [0] [0] [0;1;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;0] [1;1;0] [0;1;0] [1;1] [0] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2996_19 : ~halts (TM_from_str "1RB1RF_0LC0RF_1RA1LD_1LE0LG_1LC1LC_1RB0RF_0LD---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D F [1] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2996_20 : ~halts (TM_from_str "1RB1RF_0LC0RG_0LD0RB_1LE0LA_1RA1LD_0RA1RF_---0RC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D F [1] [1] [1;1] [0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1] [0;1] [1;1] (@nil Sym) [1] [1] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2996_22 : ~halts (TM_from_str "1RB1RF_0LC1LA_---0LD_1LE0LA_1LA1LG_0RA1RF_---1LD") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D F [1] [1] [1;1;1] [0;1;1] [1;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2996_23 : ~halts (TM_from_str "1RB1RF_0LC1LA_0LD0RB_1LE0LA_1LA1LG_0RA1RF_---1LD") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D F [1] [1] [1;1;1] [0;1;1] [1;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2996_24 : ~halts (TM_from_str "1RB1RF_0LC1LA_0RB0LD_1LE0LA_1LC1LG_0RA1RF_---1LD") c0.
Proof. solve_becpos7_vm 5000%N 5%nat D F [1] [1] [1;1;1] [0;1;1] [1;1;1] (@nil Sym) 15000%N. Qed.
