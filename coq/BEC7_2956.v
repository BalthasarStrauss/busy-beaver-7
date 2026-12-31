(* BEC7_2956.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2956) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2956_00 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RF1RD_---1LE_1LB0LE_0LG0RA_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LF_1LF1LD_---1RE_1RB0RE_0RG0LA_0RA1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2956_01 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RF1RD_---1LE_1LB0LE_0LG0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LF_1LF1LD_---1RE_1RB0RE_0RG0LA_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2956_02 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RF1RD_---1LE_1LB0LE_0LG0RA_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LF_1LF1LD_---1RE_1RB0RE_0RG0LA_1LF1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2956_03 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RF1RD_---1LE_1LB0LE_1LG0RA_1RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LF_1LF1LD_---1RE_1RB0RE_1RG0LA_1LG1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2956_04 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RF1RD_---1LE_1RF0LE_0LG0RA_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LF_1LF1LD_---1RE_1LF0RE_0RG0LA_1LA1RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2956_05 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RF1RD_1LE0LC_1LB0LE_0LG0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LF_1LF1LD_1RE0RC_1RB0RE_0RG0LA_1LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2956_06 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RF1RD_1RA1LE_1LB0LE_0LG0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LF_1LF1LD_1LA1RE_1RB0RE_0RG0LA_0RC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2956_07 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RF1RD_1RB1LE_1LB0LE_0LG0RA_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LF_1LF1LD_1LB1RE_1RB0RE_0RG0LA_1RA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2956_08 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RF1RD_1RB1LE_1LB0LE_0LG0RA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LF_1LF1LD_1LB1RE_1RB0RE_0RG0LA_1LD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2956_09 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RF1RD_1RG1LE_1LB0LE_0LD0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LF_1LF1LD_1LG1RE_1RB0RE_0RD0LA_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2956_10 : ~halts (TM_from_str "1RB1RC_1LC0RG_0LF1LD_0LE1LB_1LF---_1RA0LF_0RD0RG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C G [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2956_11 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RD1RC_0RE---_1LE0LF_1LA0LF_1RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LG_0LD1LC_0LE---_1RE0RF_1RA0RF_1LA1LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C F [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2956_13 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RE0LD_1LB0LC_---1LF_1RG1RA_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LG_0LE0RD_1RB0RC_---1RF_1LG1LA_0RF0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2956_14 : ~halts (TM_from_str "1RB1RC_1LC0RG_0RE0LD_1LB0LD_---1LF_1RG1RA_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LG_0LE0RD_1RB0RD_---1RF_1LG1LA_0RF0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2956_15 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RD0LC_1LE1RF_1LD1LB_---1RA_0LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LG_1LD0RC_1RE1LF_1RD1RB_---1LA_0RE1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2956_16 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RD0LC_1LE1RF_1RA1LB_---0LG_0LG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LG_1LD0RC_1RE1LF_1LA1RB_---0RG_0RG1LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2956_17 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RD0LC_1LE1RF_1RA1LB_---1RA_0LE1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LG_1LD0RC_1RE1LF_1LA1RB_---1LA_0RE1LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2956_18 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RD0LC_1LE1RF_1RA1LB_---1RA_0LG1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LG_1LD0RC_1RE1LF_1LA1RB_---1LA_0RG1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2956_21 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RE0LD_1LB0LC_---1LF_1RA1RG_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LG_1LE0RD_1RB0RC_---1RF_1LA1LG_0RF0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2956_22 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RE0LD_1LB0LF_1RB1LF_---1RG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LG_1LE0RD_1RB0RF_1LB1RF_---1LG_0RC0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2956_23 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RF1RD_---1LE_1LB0LE_1RA0RA_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LG_1LF1LD_---1RE_1RB0RE_1LA0LA_0RF0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2956_24 : ~halts (TM_from_str "1RB1RC_1LC0RG_1RF1RD_---1LE_1LB0LE_1RA0RA_0LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1RC0LG_1LF1LD_---1RE_1RB0RE_1LA0LA_0RF1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
