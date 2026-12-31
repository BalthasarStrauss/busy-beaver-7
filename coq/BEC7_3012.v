(* BEC7_3012.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 3012) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3012_00 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RE0LD_1LB0LD_1LG0RA_1RE---_1RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LE_1LE0RD_1RB0RD_1RG0LA_1LE---_1LG1LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3012_01 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RE0LD_1LB0LD_1LG0RA_1RE1RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LE_1LE0RD_1RB0RD_1RG0LA_1LE1LB_1LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3012_02 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RE0LD_1LB0LF_0LG0RA_1RE0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LE_1LE0RD_1RB0RF_0RG0LA_1LE0RD_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3012_04 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RE0LD_1LB1LA_0LG0RA_1RE0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LE_1LE0RD_1RB1RA_0RG0LA_1LE0RC_1LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3012_05 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RE0LD_1LB1RE_0LG0RA_1RE---_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LE_1LE0RD_1RB1LE_0RG0LA_1LE---_1LA0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3012_06 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RE0LD_1LB1RE_0LG0RA_1RE---_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LE_1LE0RD_1RB1LE_0RG0LA_1LE---_1LA0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=00001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3012_08 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RF1LD_0RE0LG_0RB0LD_---1RA_1LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LE_1LF1RD_0LE0RG_0LB0RD_---1LA_1RD0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_3012_11 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LD0LC_1RE1LB_0RA---_0RD1RG_0RA0LD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C F [1] [1] [0;1;1] [0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_3012_12 : ~halts (TM_from_str "1RB1RF_1LC0RF_0RD0LC_0LB1RE_1RF---_0LG0RC_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LF_0LD0RC_0RB1LE_1LF---_0RG0LC_1LA0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_3012_14 : ~halts (TM_from_str "1RB1RF_1LC0RF_1LG1RD_1LA0RE_1RD---_0RD1RC_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LF_1RG1LD_1RA0LE_1LD---_0LD1LC_0RF0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat C G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3012_15 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RE0LD_1LB0LC_---0RA_0LG0RA_1RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LF_1LE0RD_1RB0RC_---0LA_0RG0LA_1LA1LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3012_16 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RE0LD_1LB0LC_---1LA_0LG0RA_1RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LF_1LE0RD_1RB0RC_---1RA_0RG0LA_1LA1LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3012_17 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RE0LD_1LB0LD_---1LA_0LG0RA_1RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LF_1LE0RD_1RB0RD_---1RA_0RG0LA_1LA1LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_3012_18 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LA0LD_0RE0LC_1RA0LF_0RD---_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_0RA0RD_0LE0RC_1LA0RF_0LD---_0RE0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_3012_19 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LA0LD_0RE0LC_1RA0LF_0RD---_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_0RA0RD_0LE0RC_1LA0RF_0LD---_0RE0RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_3012_20 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LA0LD_0RE0LC_1RA0LF_0RD---_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_0RA0RD_0LE0RC_1LA0RF_0LD---_0RE1RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_3012_21 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LA0LD_0RE0LC_1RA0LF_0RD---_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_0RA0RD_0LE0RC_1LA0RF_0LD---_0RE1RD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_3012_22 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LA0LD_0RE0LC_1RA0LF_0RD---_0LE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_0RA0RD_0LE0RC_1LA0RF_0LD---_0RE1RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_3012_23 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LA0LD_0RE0LC_1RA0LF_0RD---_0LE1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_0RA0RD_0LE0RC_1LA0RF_0LD---_0RE1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_3012_24 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LA0LD_0RE0LC_1RA0RE_0RD---_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LG_0RA0RD_0LE0RC_1LA0LE_0LD---_0RE0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
