(* BEC7_2554.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2554) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2554_00 : ~halts (TM_from_str "1RB0RD_1RC0LB_1LD---_1RB1LE_0RF0LB_0RG1RF_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RB_1RD---_1LB1RE_0LF0RB_0LG1LF_0RB0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=000001 *)
Lemma bec7_2554_01 : ~halts (TM_from_str "1RB0RD_1RC0LB_1LD0LA_1RE1LB_1RF1LC_1RG---_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RB_1RD0RA_1LE1RB_1LF1RC_1LG---_1LA0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat E B [1] [0] [0;0;0;0;1;1] [0;0;0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0;1;1] [0;0;0;0;0;1] [0;1;1;1;1;1] (@nil Sym) [1] [0] E B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2554_03 : ~halts (TM_from_str "1RB0RD_1RC0LB_1LD1RE_---1LB_0LF0RF_1RG0LE_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RB_1RD1LE_---1RB_0RF0LF_1LG0RE_1LA0RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C B [1] [1] [1;0;0;1] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;0;1] [1;0;0;0] [1;1;1;0] [1] [1] [1] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2554_07 : ~halts (TM_from_str "1RB0RD_1RC0LD_1LB0RF_0RE0LD_1RF---_0LG1RA_0LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RD_1RB0LF_0LE0RD_1LF---_0RG1LA_0RF1RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2554_08 : ~halts (TM_from_str "1RB0RD_1RC0LD_1LB0RF_0RE0LD_1RF---_0LG1RA_1RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RD_1RB0LF_0LE0RD_1LF---_0RG1LA_1LB1RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2554_09 : ~halts (TM_from_str "1RB0RD_1RC0LD_1LD0RF_0RG1LE_1LB1RB_0LF1RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RD_1RD0LF_0LG1RE_1RB1LB_0RF1LA_1LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C E [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10000 *)
Lemma bec7_2554_10 : ~halts (TM_from_str "1RB0RD_1RC0LD_1LD0RF_1RF1LE_0LC1RB_0RE1RG_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RD_1RD0LF_1LF1RE_0RC1LB_0LE1LG_1LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C E [1] [1] [0;0;0;0;0] [1;0;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0;0] [1;0;0;0;0] [1;1;1;1;1] [1] [1] [1] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=01 *)
Lemma bec7_2554_11 : ~halts (TM_from_str "1RB0RD_1RC0LE_0LA0RC_1LD1LA_0RF1LF_1LG0LF_1LB---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E C [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=0 d1=01 *)
Lemma bec7_2554_12 : ~halts (TM_from_str "1RB0RD_1RC0LE_0RD---_1LE0RA_0LF1LG_1RF0LB_1RD0LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G D [0] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [0] [0] G D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2554_14 : ~halts (TM_from_str "1RB0RD_1RC0LF_0RD0LG_1LE0RA_0LB---_1LC0RE_1LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RF_0LD0RG_1RE0LA_0RB---_1RC0LE_1RF0RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C G [1] [0] [1;1;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [0;1;0;0] [1;0;0;1] [0;1] [1] [0] C G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2554_15 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LD0RF_---1LE_1RC0LE_0RG1RA_1LF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RF_1RD0LF_---1RE_1LC0RE_0LG1LA_1RF1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2554_16 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LD0RF_---1LE_1RC0LE_0RG1RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RF_1RD0LF_---1RE_1LC0RE_0LG1LA_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2554_17 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LD0RF_---1LE_1RC0LE_0RG1RA_1RC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RF_1RD0LF_---1RE_1LC0RE_0LG1LA_1LC1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2554_18 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LD0RF_---1LE_1RC0LE_1RG1RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RF_1RD0LF_---1RE_1LC0RE_1LG1LA_1RC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2554_19 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LD0RF_---1LE_1RC0LE_1RG1RA_1LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RF_1RD0LF_---1RE_1LC0RE_1LG1LA_1RG0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2554_20 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LD0RF_0RC1LE_1RC0LE_0RG1RA_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RF_1RD0LF_0LC1RE_1LC0RE_0LG1LA_1RC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2554_21 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LD0RF_0RF1LE_1RC0LE_0RG1RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RF_1RD0LF_0LF1RE_1LC0RE_0LG1LA_1RD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2554_22 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LD0RF_0RG1LE_1RC0LE_0RC1RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RF_1RD0LF_0LG1RE_1LC0RE_0LC1LA_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2554_23 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LD0RF_1RA1LE_1RC0LE_1RG1RA_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RF_1RD0LF_1LA1RE_1LC0RE_1LG1LA_0RA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2554_24 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LD0RF_1RB1LE_1RC0LE_0RG1RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1LC0RF_1RD0LF_1LB1RE_1LC0RE_0LG1LA_0LC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
