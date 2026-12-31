(* BEC7_2374.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2374) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=0100 *)
Lemma bec7_2374_00 : ~halts (TM_from_str "1RB0LD_0RC0RB_1RD0RC_0RE0RB_1LF1RB_0LG---_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LB_1LD0LC_0LE0LB_1RF1LB_0RG---_1RA0RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D F [1] [0] [0;0;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;0;0] [0;1;0;1] [0;1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2374_01 : ~halts (TM_from_str "1RB0LD_0RC0RB_1RD1LA_1LE1RF_---1LF_0LG0LG_0LA1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2374_02 : ~halts (TM_from_str "1RB0LD_0RC0RC_0RD1RC_1LE0LB_1LF---_1LB0LG_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LC_0LD1LC_1RE0RB_1RF---_1RB0RG_1RA0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2374_03 : ~halts (TM_from_str "1RB0LD_0RC0RC_1RD1RC_1LE0LB_---1LF_1LB0LG_1LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LC_1LD1LC_1RE0RB_---1RF_1RB0RG_1RA0RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C G [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=0 d1=10101 *)
Lemma bec7_2374_06 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LA---_1LE1RF_0RF1LF_1RA1LG_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_1RA---_1RE1LF_0LF1RF_1LA1RG_1RF0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat D F [0] [1] [1;1;1;0;1] [1;0;1;0;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1;0;1] [1;0;1;0;1] [1;1;1;1;0] [1] [0] [1] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=0 d1=10101 *)
Lemma bec7_2374_07 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LA---_1LE1RF_1LF0RF_1RA0LG_0RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_1RA---_1RE1LF_1RF0LF_1LA0RG_0LD1RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat D F [0] [1] [1;1;1;0;1] [1;0;1;0;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1;0;1] [1;0;1;0;1] [1;1;1;1;0] [1] [0] [1] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=0 d1=10101 *)
Lemma bec7_2374_12 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LA---_1LE1RF_1LF1LF_1RA0LG_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_1RA---_1RE1LF_1RF1RF_1LA0RG_1LD1RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat D F [0] [1] [1;1;1;0;1] [1;0;1;0;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1;0;1] [1;0;1;0;1] [1;1;1;1;0] [1] [0] [1] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=0 d1=10101 *)
Lemma bec7_2374_13 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LA---_1LE1RF_1LF1LF_1RA1LG_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_1RA---_1RE1LF_1RF1RF_1LA1RG_1RF0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat D F [0] [1] [1;1;1;0;1] [1;0;1;0;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1;0;1] [1;0;1;0;1] [1;1;1;1;0] [1] [0] [1] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=0 d1=10101 *)
Lemma bec7_2374_15 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LA---_1LE1RG_1RF1LG_1RD1LE_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LD_1RA---_1RE1LG_1LF1RG_1LD1RE_1LA0RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat D G [0] [1] [1;1;1;0;1] [1;0;1;0;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1;0;1] [1;0;1;0;1] [1;1;1;1;0] [1] [0] [1] D G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2374_19 : ~halts (TM_from_str "1RB0LD_0RC0RE_0RD0RF_1LA0LD_1LB1RF_0RG1RE_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LE_0LD0LF_1RA0RD_1RB1LF_0LG1LE_1RD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat F D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2374_20 : ~halts (TM_from_str "1RB0LD_0RC0RF_1LD1RE_1LE---_0RB0LA_1LG0RD_0LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC0LF_1RD1LE_1RE---_0LB0RA_1RG0LD_0RG1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F G [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;0] [1] [0] [0] F G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=0100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=1000 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=0 d1=0100 *)
Lemma bec7_2374_23 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LB1LD_1LE1LD_0LF1LE_1LA---_0RB1RA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat F B [0] [0] [0;0;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;0;0] [1;0;1;0] [0;1] [0] [0] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=0 d1=0100 *)
Lemma bec7_2374_24 : ~halts (TM_from_str "1RB0LD_0RC0RG_1LD0LB_1LE1LD_0LF0RD_1LA---_0RB1RA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat F B [0] [0] [0;0;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;0;0] [1;0;1;0] [0;1] [0] [0] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
