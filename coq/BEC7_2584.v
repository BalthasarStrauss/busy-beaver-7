(* BEC7_2584.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2584) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2584_01 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD1RE_1LB0LA_1RA0RD_---0RG_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RB_1RD1LE_1RB0RA_1LA0LD_---0LG_0RD0LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E B [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] E B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2584_02 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD1RE_1LB0LA_1RA0RD_---0RG_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RB_1RD1LE_1RB0RA_1LA0LD_---0LG_0RD0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E B [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] E B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2584_03 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD1RE_1LB0LA_1RA0RD_---1RG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RB_1RD1LE_1RB0RA_1LA0LD_---1LG_0RC1RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E B [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] E B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2584_04 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD1RE_1LB0LA_1RA0RD_---1RG_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RB_1RD1LE_1RB0RA_1LA0LD_---1LG_1LA1RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E B [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] E B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2584_05 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD1RG_1RE---_0RF1LF_0LC1LB_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RB_1RD1LG_1LE---_0LF1RF_0RC1RB_1LA0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G B [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] G B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2584_07 : ~halts (TM_from_str "1RB0RF_0RC0LB_1RD1RG_0LD1LE_1LB0RA_---1RG_1RA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RB_1LD1LG_0RD1RE_1RB0LA_---1LG_1LA0RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A B [1] [0] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1] [0] A B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0011 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10000 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2584_10 : ~halts (TM_from_str "1RB0RF_0RC0LC_1LD0LE_1LE0LC_0RA0LD_1RE1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RC_1RD0RE_1RE0RC_0LA0RD_1LE1LG_0LE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [0] [1] [0;1] [1;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1] [1;1] [1;0] [1] [0] [1] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1010 *)
Lemma bec7_2584_12 : ~halts (TM_from_str "1RB0RF_0RC0LC_1RD1RF_1LE0LE_0RC0LD_1RG---_1RB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RC_1LD1LF_1RE0RE_0LC0RD_1LG---_1LB0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0;0;0] [1;0;1;0] [1;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2584_13 : ~halts (TM_from_str "1RB0RF_0RC0LD_0LC1RD_0RE1RA_1LF---_1LG0RG_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_0RC1LD_0LE1LA_1RF---_1RG0LG_1LB0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2584_14 : ~halts (TM_from_str "1RB0RF_0RC0LD_0LD1RD_0RE1RA_1LF---_1LG0RG_1RB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_0RD1LD_0LE1LA_1RF---_1RG0LG_1LB0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0011 *)
Lemma bec7_2584_15 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LC1RB_1LG1RE_1RA---_1LD0RD_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RC1LB_1RG1LE_1LA---_1RD0LD_1RB0RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A G [1] [0] [0;1;1;0] [0;0;1;1] [0;0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;1] [1;0;1;1] [0;0;1;1] [1] [0] A G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2584_16 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD0LC_1LE1RA_1RB0LE_1RD0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD0RC_1RE1LA_1LB0RE_1LD0LG_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2584_17 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD0LC_1LE1RA_1RB0LE_1RG0RE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD0RC_1RE1LA_1LB0RE_1LG0LE_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2584_18 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD0LF_1LE1RA_1RB0LE_0RG0RE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD0RF_1RE1LA_1LB0RE_0LG0LE_1LD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2584_19 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD0RA_1LE1RA_1RB0LE_0LB1RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD0LA_1RE1LA_1LB0RE_0RB1LG_---1RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2584_20 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD0RA_1LE1RA_1RB0LE_1LD1RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD0LA_1RE1LA_1LB0RE_1RD1LG_---1RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2584_21 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD0RA_1LE1RE_1RB0LE_1LD1RG_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD0LA_1RE1LE_1LB0RE_1RD1LG_---1RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2584_23 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1LE_1LB0LG_1RA---_0RA1RC_0LD1RG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=1110 *)
Lemma bec7_2584_24 : ~halts (TM_from_str "1RB0RF_0RC0LD_1LD1RA_0LE0LB_1LB0RF_0RG---_1RE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0RD_1RD1LA_0RE0RB_1RB0LF_0LG---_1LE1LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G E [0] [0] [1;0;1;0] [1;1;1;0] [0;1;1;0] [1;1] 15000%N. Qed.
