(* BEC7_2514.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2514) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2514_04 : ~halts (TM_from_str "1RB0RB_1LC0RF_1LD1RA_0RE0LD_1LC1RE_1RD0RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LF_1RD1LA_0LE0RD_1RC1LE_1LD0LG_1LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2514_05 : ~halts (TM_from_str "1RB0RB_1LC0RF_1LD1RA_0RE0LD_1LC1RE_1RD1RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LF_1RD1LA_0LE0RD_1RC1LE_1LD1LG_0RB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2514_07 : ~halts (TM_from_str "1RB0RB_1LC0RG_0RD0LC_0RE0LD_1LF1RE_1LD1RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LG_0LD0RC_0LE0RD_1RF1LE_1RD1LA_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2514_08 : ~halts (TM_from_str "1RB0RB_1LC0RG_0RE0LD_0LC1RB_0LF---_1RF1RA_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LG_0LE0RD_0RC1LB_0RF---_1LF1LA_1RD1LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat G C [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] G C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2514_09 : ~halts (TM_from_str "1RB0RB_1LC0RG_1LE1LD_1LC1RF_0RD0LE_1LG1RF_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LG_1RE1RD_1RC1LF_0LD0RE_1RG1LF_---1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2514_11 : ~halts (TM_from_str "1RB0RB_1LC0RG_1RE0LD_0LC1RB_1RF---_1RF1RA_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LG_1LE0RD_0RC1LB_1LF---_1LF1LA_1RD1LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat G C [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] G C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2514_12 : ~halts (TM_from_str "1RB0RB_1LC0RG_1RE0LD_0LC1RB_1RF1RC_1RA---_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC0LG_1LE0RD_0RC1LB_1LF1LC_1LA---_1RD1LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat G C [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] G C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2514_13 : ~halts (TM_from_str "1RB0RB_1LC1LE_0LD1LC_1RA0LF_0RA1RA_1LG0RF_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=01 *)
Lemma bec7_2514_14 : ~halts (TM_from_str "1RB0RB_1LC1RA_---0LD_1RE0LF_1LD0RG_0RG0LF_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_---0RD_1LE0RF_1RD0LG_0LG0RF_1RE0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat A F [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=01 *)
Lemma bec7_2514_15 : ~halts (TM_from_str "1RB0RB_1LC1RA_---0LD_1RE1LF_0RD0RG_1LD1RC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_---0RD_1LE1RF_0LD0LG_1RD1LC_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat A F [1] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=01 *)
Lemma bec7_2514_16 : ~halts (TM_from_str "1RB0RB_1LC1RA_---0LD_1RE1LF_1LD0RG_1LD1RC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_---0RD_1LE1RF_1RD0LG_1RD1LC_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat A F [1] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=01 *)
Lemma bec7_2514_17 : ~halts (TM_from_str "1RB0RB_1LC1RA_---1LD_0LE1RE_1LF0LE_1RF0RG_0RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_---1RD_0RE1LE_1RF0RE_1LF0LG_0LA0RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat A E [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [0] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=01 *)
Lemma bec7_2514_18 : ~halts (TM_from_str "1RB0RB_1LC1RA_---1LD_0LE1RE_1LF0LE_1RF0RG_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_---1RD_0RE1LE_1RF0RE_1LF0LG_0LA1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat A E [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [0] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2514_19 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LD0LC_0LE0RF_1LF1RE_1RD1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0RD0RC_0RE0LF_1RF1LE_1LD1RG_1RB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2514_20 : ~halts (TM_from_str "1RB0RB_1LC1RA_0RD0LC_1LB1RE_---1RF_1LA0RG_0RD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0LD0RC_1RB1LE_---1LF_1RA0LG_0LD0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=01 *)
Lemma bec7_2514_21 : ~halts (TM_from_str "1RB0RB_1LC1RA_0RE0LD_1LE1LG_1LC1LF_1LA---_1LD1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_0LE0RD_1RE1RG_1RC1RF_1RA---_1RD1LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat A G [1] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=01 *)
Lemma bec7_2514_22 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LA0LD_1LE1LF_1LC0LG_1LD1RC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RA0RD_1RE1RF_1RC0RG_1RD1LC_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat A F [1] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=01 *)
Lemma bec7_2514_23 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LA0LD_1LE1LF_1LC0LG_1LD1RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RA0RD_1RE1RF_1RC0RG_1RD1LC_0LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat A F [1] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=01 *)
Lemma bec7_2514_24 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LA0LD_1LE1LF_1LC1LG_1LD1RC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LA_1RA0RD_1RE1RF_1RC1RG_1RD1LC_1RA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat A F [1] [1] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [1] A F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
