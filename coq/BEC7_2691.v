(* BEC7_2691.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2691) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2691_00 : ~halts (TM_from_str "1RB1LD_0LC1RF_0RD1RC_1LE0RC_1LF0LE_0RG0LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC1LF_0LD1LC_1RE0LC_1RF0RE_0LG0RE_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=00001 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2691_03 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1LF_1LE0RE_1LG0LF_1RG0LB_0LA0RG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D G [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] D G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2691_04 : ~halts (TM_from_str "1RB1LD_0RC---_1RD0RF_1LE1RC_0LA0LE_0RG1RC_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_1LD0LF_1RE1LC_0RA0RE_0LG1LC_0RG0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2691_05 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LA0RB_0RB1LE_0LF---_1RC0LG_1LF1RG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G C [0] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;0] [0;1] [0] [0] G C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2691_06 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LA1RE_0RC0LD_1RF0RG_1RC1RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RA_1RA1LE_0LC0RD_1LF0LG_1LC1LC_0LE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat E D [1] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [1] [0] E D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2691_07 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LC1LD_0LE0LG_1RF0LD_0RF0RC_---0RA") c0.
Proof. solve_becpos7_vm 5000%N 1%nat E F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=001 *)
Lemma bec7_2691_08 : ~halts (TM_from_str "1RB1LD_0RC0LA_1RD0RE_1LE0LF_0LG1RA_1LA1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RA_1LD0LE_1RE0RF_0RG1LA_1RA1LA_0LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B D [1] [1] [1;0;1] [0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;1] [0;0;1] [1;0;1] (@nil Sym) [1] [1] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2691_09 : ~halts (TM_from_str "1RB1LD_0RC0LB_0LD---_0RE1RD_1LF0RA_1LG---_0RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RB_0RD---_0LE1LD_1RF0LA_1RG---_0LD0RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2691_10 : ~halts (TM_from_str "1RB1LD_0RC0LB_0LD---_0RE1RD_1LF0RA_1LG1LB_0RD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RB_0RD---_0LE1LD_1RF0LA_1RG1RB_0LD1LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2691_11 : ~halts (TM_from_str "1RB1LD_0RC0LB_0LD---_0RE1RD_1LF0RA_1LG1RD_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RB_0RD---_0LE1LD_1RF0LA_1RG1LD_0LF0RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2691_12 : ~halts (TM_from_str "1RB1LD_0RC0LB_0LD---_0RE1RF_1LF0RA_1LG1RD_0RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RB_0RD---_0LE1LF_1RF0LA_1RG1LD_0LD0RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=00001 *)
Lemma bec7_2691_13 : ~halts (TM_from_str "1RB1LD_0RC0LD_0RD---_1LE0RB_1RF0LE_0LA1RG_1RD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RD_0LD---_1RE0LB_1LF0RE_0RA1LG_1LD1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [0] [1] [1;0;0;0;1] [0;0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;0;0;1] [0;0;0;0;1] [1;1;1;0;0] (@nil Sym) [0] [1] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=00001 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2691_15 : ~halts (TM_from_str "1RB1LD_0RC0LD_1LA1RE_1LB0LD_1RF0RG_1RC1RC_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RD_1RA1LE_1RB0RD_1LF0LG_1LC1LC_0LE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat E D [1] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [1] [0] E D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=7 qL=1 d1=100 *)
Lemma bec7_2691_16 : ~halts (TM_from_str "1RB1LD_0RC0LD_1RD0RE_0LA0LD_1LB1RF_1RG---_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RD_1LD0LE_0RA0RD_1RB1LF_1LG---_1LE0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 7%nat E D [1] [0] [0;0;0] [1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;0;0] [1;1;1] [1] [1] [0] E D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2691_17 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD---_1LE0RG_1RF1LA_1RD1RF_0LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_1LD---_1RE0LG_1LF1RA_1LD1LF_0RG0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D A [1] [1] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2691_18 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD0LF_1LE0RG_1RC1LA_---1RE_0LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_1LD0RF_1RE0LG_1LC1RA_---1LE_0RG0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D A [1] [1] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2691_19 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD1RC_1LE0RG_1LF1LA_0RC---_0LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RE_1LD1LC_1RE0LG_1RF1RA_0LC---_0RG0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D A [1] [1] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2691_20 : ~halts (TM_from_str "1RB1LD_0RC0LF_1LD0RG_1LE0LD_0RF0LD_---1RA_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RF_1RD0LG_1RE0RD_0LF0RD_---1LA_0LA0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2691_21 : ~halts (TM_from_str "1RB1LD_0RC0LG_0LD---_0RE1RD_1LF0RA_1LG1RB_0RD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC0RG_0RD---_0LE1LD_1RF0LA_1RG1LB_0LD1RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D F [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=00001 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2691_23 : ~halts (TM_from_str "1RB1LD_0RC0RB_0LD1LD_1LE0LG_0LF0RA_1RA1LA_---0LB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] E B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2691_24 : ~halts (TM_from_str "1RB1LD_0RC0RB_0LD1LD_1LE0LG_0LF0RA_1RA1LC_---0LB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.
