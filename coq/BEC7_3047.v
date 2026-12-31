(* BEC7_3047.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 3047) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_3047_01 : ~halts (TM_from_str "1RB1RG_1RC0RG_1LD0LE_0RF0LE_0LD1RC_1RA---_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LG_1RD0RE_0LF0RE_0RD1LC_1LA---_0LF1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3047_02 : ~halts (TM_from_str "1RB1RG_1RC0RG_1LD0RB_0RE1LD_1RA0LF_0LD---_0RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LG_1RD0LB_0LE1RD_1LA0RF_0RD---_0LF0RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C D [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [1] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3047_03 : ~halts (TM_from_str "1RB1RG_1RC0RG_1LD0RB_0RF0LE_0LD1RC_1RA---_0RF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LG_1RD0LB_0LF0RE_0RD1LC_1LA---_0LF0RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_3047_05 : ~halts (TM_from_str "1RB1RG_1RC0RG_1LD1LE_0LE1RC_0RF0LD_1RA---_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LG_1RD1RE_0RE1LC_0LF0RD_1LA---_0LF1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;1] [1;1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3047_07 : ~halts (TM_from_str "1RB1RG_1RC0RG_1RD---_1RE0LF_1LF1RD_0RG1LE_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LG_1LD---_1LE0RF_1RF1LD_0LG1RE_0LB1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E E [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_3047_08 : ~halts (TM_from_str "1RB1RG_1RC0RG_1RD0LC_1LE1RC_0RF1LD_0RB1RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LG_1LD0RC_1RE1LC_0LF1RD_0LB1LA_---0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C C [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3047_09 : ~halts (TM_from_str "1RB1RG_1RC1LB_0RD0RE_0LE---_1LF0LE_1RG1LE_1RA0RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=01 *)
Lemma bec7_3047_10 : ~halts (TM_from_str "1RB1RG_1RC1LD_0LD0RE_1LB0LB_1RA1RF_1RE1LC_1RD---") c0.
Proof. solve_becpos7_vm 5000%N 2%nat D F [1] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_3047_11 : ~halts (TM_from_str "1RB1RG_1RC1LD_1LD0RE_1RE0LD_0LF0RA_1RB1LC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RD_1RD0LE_1LE0RD_0RF0LA_1LB1RC_1LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_3047_12 : ~halts (TM_from_str "1RB1RG_1RC1LE_1LD1RC_0RF1RE_1RA0RD_1LF0LA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RE_1RD1LC_0LF1LE_1LA0LD_1RF0RA_0RF---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C A [1] [0] [0;0;0] [1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;1] [1;1;1] [1;1;1] [1] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=011 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=0 d1=0101 *)
Lemma bec7_3047_14 : ~halts (TM_from_str "1RB1RG_1RC1LF_1LD1LF_0RA1LE_0LE1LA_---0LC_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RF_1RD1RF_0LA1RE_0RE1RA_---0RC_1LE0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat D D [0] [1] [0;1;1;1] [0;1;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;1] [0;1;0;1] [1;1;0;0] (@nil Sym) [0] [1] D D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=1 d1=0100 *)
Lemma bec7_3047_15 : ~halts (TM_from_str "1RB1RG_1RC1LG_0RD0LD_1LE0RA_0LF---_0RA0LB_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RG_0LD0RD_1RE0LA_0RF---_0LA0RB_0RC1LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat C B [1] [0] [0;1;1;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;1;0;0] [1;0;0;1] [0;1] [1] [0] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=1 d1=0100 *)
Lemma bec7_3047_16 : ~halts (TM_from_str "1RB1RG_1RC1LG_0RD0LD_1LE0RA_0LF---_1LC0LB_0LC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1RG_0LD0RD_1RE0LA_0RF---_1RC0RB_0RC1LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat C B [1] [0] [0;1;1;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;1;0;0] [1;0;0;1] [0;1] [1] [0] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3047_17 : ~halts (TM_from_str "1RB1RG_1RC1LG_0RD0RC_0LE0LA_0LF---_1LD1RG_1LB0LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=1 d1=1010 *)
Lemma bec7_3047_18 : ~halts (TM_from_str "1RB1RG_1RC1RA_0LD0RD_1LE0RE_0RF0LE_1LC0RA_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LA_0RD0LD_1RE0LE_0LF0RE_1RC0LA_1LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat B E [1] [0] [0;0;0;0] [1;0;1;0] [1;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_3047_19 : ~halts (TM_from_str "1RB1RG_1RC1RB_0RD---_0RE0LD_1LE1LF_1RA1LA_1LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LB_0LD---_0LE0RD_1RE1RF_1LA1RA_1RD0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat G D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_3047_20 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RB_0RF0LE_0LD1LC_1RD1RA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD0LB_0LF0RE_0RD1RC_1LD1LA_0LC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [0] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;0] [0;1] [0] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3047_21 : ~halts (TM_from_str "1RB1RG_1RC1RB_1LD0RF_---1LE_1RC0LE_0RB1RA_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LB_1RD0LF_---1RE_1LC0RE_0LB1LA_---0LF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=0001 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_3047_24 : ~halts (TM_from_str "1RB1RG_1RC1RC_1LD0RF_---0LE_1LF0LE_1RA0RG_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC1LC_1RD0LF_---0RE_1RF0RE_1LA0LG_0LF0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B E [1] [0] [1;0;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;0;0] [0;1;0;0] [1;0;1;1] [0;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
