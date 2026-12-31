(* BEC7_2586.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2586) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2586_00 : ~halts (TM_from_str "1RB0RF_0RC0LG_1LD1RD_1LE1RA_1RB0LE_---0RE_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RG_1RD1LD_1RE1LA_1LB0RE_---0LE_0RD1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2586_01 : ~halts (TM_from_str "1RB0RF_0RC0LG_1LD1RD_1LE1RA_1RB0LE_---0RE_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RG_1RD1LD_1RE1LA_1LB0RE_---0LE_1LB1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2586_02 : ~halts (TM_from_str "1RB0RF_0RC0LG_1LD1RD_1LE1RA_1RB0LE_---0RG_1RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RG_1RD1LD_1RE1LA_1LB0RE_---0LG_1LB1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2586_03 : ~halts (TM_from_str "1RB0RF_0RC0RB_0LD1LA_1LE0LF_0LA1LE_1LC1RG_0RD---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2586_04 : ~halts (TM_from_str "1RB0RF_0RC0RC_1LD0LC_1LE1RE_0RA0LD_1RC1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LC_1RD0RC_1RE1LE_0LA0RD_1LC1LG_0LE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [1;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0] [1;1] [0;1] [1;1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2586_05 : ~halts (TM_from_str "1RB0RF_0RC0RC_1LD0LE_1LE0LC_0RA0LD_1RE1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LC_1RD0RE_1RE0RC_0LA0RD_1LE1LG_0LE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [0] [1] [0;1] [1;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1] [1;1] [1;0] [1] [0] [1] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2586_07 : ~halts (TM_from_str "1RB0RF_0RC0RD_0LD---_0RE1LA_1LF1RA_1LG0LG_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_0RD---_0LE1RA_1RF1LA_1RG0RG_1RA1RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D A [0] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2586_08 : ~halts (TM_from_str "1RB0RF_0RC0RD_1LA0LA_0LE0RG_1RF---_1LC0LC_0RE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LD_1RA0RA_0RE0LG_1LF---_1RC0RC_0LE1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C A [0] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=0100 *)
Lemma bec7_2586_09 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD0LF_1RB---_1LF1RA_1LG0RD_0LB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD0RF_1LB---_1RF1LA_1RG0LD_0RB0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C G [0] [1] [1;1;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [0;1;0;0] [1;1;0;1] [0;1] [0] [1] C G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2586_10 : ~halts (TM_from_str "1RB0RF_0RC0RG_1LD1RD_1LE1RA_1RB0LE_---0RE_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LG_1RD1LD_1RE1LA_1LB0RE_---0LE_0RA1RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G E [0] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [0] [0] G E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2586_11 : ~halts (TM_from_str "1RB0RF_0RC0RG_1LD1RD_1LE1RA_1RB0LE_---0RE_0LE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LG_1RD1LD_1RE1LA_1LB0RE_---0LE_0RE1RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G E [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2586_12 : ~halts (TM_from_str "1RB0RF_0RC0RG_1LD1RD_1LE1RA_1RB0LE_---0RE_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LG_1RD1LD_1RE1LA_1LB0RE_---0LE_0RE1RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G E [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2586_13 : ~halts (TM_from_str "1RB0RF_0RC0RG_1LD1RD_1LE1RA_1RB0LE_---0RE_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LG_1RD1LD_1RE1LA_1LB0RE_---0LE_1RC0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2586_14 : ~halts (TM_from_str "1RB0RF_0RC1LA_1LD0LE_0LE1RC_0RA0LC_1RE1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RA_1RD0RE_0RE1LC_0LA0RC_1LE1LG_0LE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [0;1] [0;1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2586_15 : ~halts (TM_from_str "1RB0RF_0RC1LC_1LD1RF_1LE---_1RB0LE_0RA1RG_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RC_1RD1LF_1RE---_1LB0RE_0LA1LG_1RB1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2586_16 : ~halts (TM_from_str "1RB0RF_0RC1LC_1LD1RF_1LE---_1RB0LE_0RA1RG_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RC_1RD1LF_1RE---_1LB0RE_0LA1LG_1LA0RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2586_17 : ~halts (TM_from_str "1RB0RF_0RC1LC_1LD1RF_1LE---_1RB0LE_0RE1RG_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RC_1RD1LF_1RE---_1LB0RE_0LE1LG_1RB1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2586_18 : ~halts (TM_from_str "1RB0RF_0RC1LC_1LD1RF_1LE---_1RB0LE_0RE1RG_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1RC_1RD1LF_1RE---_1LB0RE_0LE1LG_1LA0RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=100 *)
Lemma bec7_2586_19 : ~halts (TM_from_str "1RB0RF_0RC1LE_1LD0LC_0RB0LG_1RA---_1RG1RE_1LC0RD") c0.
Proof. solve_becpos7_vm 5000%N 2%nat D F [1] [0] [1;1;0] [1;0;0] [1;0;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2586_21 : ~halts (TM_from_str "1RB0RF_0RC1RB_0LC1RD_0RE1RA_1LF---_1LG0RG_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LB_0RC1LD_0LE1LA_1RF---_1RG0LG_1LB0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2586_22 : ~halts (TM_from_str "1RB0RF_0RC1RB_1LD1RD_1LE1RA_0LA0LA_0LE0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LB_1RD1LD_1RE1LA_0RA0RA_0RE0LG_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2586_23 : ~halts (TM_from_str "1RB0RF_0RC1RB_1LD1RE_1LD0LA_0LA1RA_0LE0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LB_1RD1LE_1RD0RA_0RA1LA_0RE0LG_1LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B A [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2586_24 : ~halts (TM_from_str "1RB0RF_0RC1RB_1LD1RF_1LE0RB_0RC0LC_0LE0RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC1LB_1RD1LF_1RE0LB_0LC0RC_0RE0LG_1LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
