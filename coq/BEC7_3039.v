(* BEC7_3039.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 3039) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3039_00 : ~halts (TM_from_str "1RB1RG_1LC0RD_---0LD_1RE0LD_0RF1RE_1LB1RA_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LD_---0RD_1LE0RD_0LF1LE_1RB1LA_1RE0LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] E D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3039_01 : ~halts (TM_from_str "1RB1RG_1LC0RD_---0LD_1RE0LD_0RF1RE_1LB1RA_1RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LD_---0RD_1LE0RD_0LF1LE_1RB1LA_1LE0LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] E D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=0 d1=001 *)
Lemma bec7_3039_02 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LD0LC_1RE0LB_0RF---_1LG1RD_0RA0RF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [0] [1] [1;0;1] [0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;1] [0;0;1] [0;1;0] (@nil Sym) [0] [1] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_3039_03 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LF1LA_0RB1RE_0RB0RA_0LC1LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LD_0RF1RA_0LB1LE_0LB0LA_0RC1RB_---0RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=1010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=0 d1=001 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=2 qL=1 d1=100 *)
Lemma bec7_3039_06 : ~halts (TM_from_str "1RB1RG_1LC0RD_1LD0LC_0RE0LB_0RC1LF_1RF0RA_1RF---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat D A [1] [0] [1;1;0] [1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0] [1;0;0] [1;0;1] [1] [1] [0] D A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=0 d1=001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3039_09 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RD0LC_0LE0RA_1RA1RF_0LF1LB_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LD_1LD0RC_0RE0LA_1LA1LF_0RF1RB_1LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=1000 *)
Lemma bec7_3039_10 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RG1LD_1LE0LD_1LF0RD_1LC---_1RA0RG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C G [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3039_11 : ~halts (TM_from_str "1RB1RG_1LC0RD_1RG1LD_1LE0LE_0RF0LD_0RB0LE_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LD_1LG1RD_1RE0RE_0LF0RD_0LB0RE_---1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3039_12 : ~halts (TM_from_str "1RB1RG_1LC0RE_---1LD_1RB0LA_0RA1RF_1LA0RC_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_---1RD_1LB0RA_0LA1LF_1RA0LC_0RD1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3039_13 : ~halts (TM_from_str "1RB1RG_1LC0RE_---1LD_1RB0LA_0RA1RF_1RA0RC_0LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_---1RD_1LB0RA_0LA1LF_1LA0LC_0RD0RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3039_14 : ~halts (TM_from_str "1RB1RG_1LC0RE_---1LD_1RB0LA_0RA1RF_1RA0RC_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_---1RD_1LB0RA_0LA1LF_1LA0LC_0RD1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3039_15 : ~halts (TM_from_str "1RB1RG_1LC0RE_---1LD_1RB0LD_0RA1RF_1RA0RC_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_---1RD_1LB0RD_0LA1LF_1LA0LC_1LB1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3039_16 : ~halts (TM_from_str "1RB1RG_1LC0RE_---1LD_1RB0LD_0RA1RF_1RG0RC_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_---1RD_1LB0RD_0LA1LF_1LG0LC_1LB0RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3039_17 : ~halts (TM_from_str "1RB1RG_1LC0RE_---1LD_1RB0LD_0RG1RF_1RA0RC_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_---1RD_1LB0RD_0LG1LF_1LA0LC_1LB1LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] G D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_3039_18 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LA0LD_1RE0LC_0LF0RF_1RA0RF_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_0RA0RD_1LE0RC_0RF0LF_1LA0LF_0LD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_3039_19 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LC0LD_1RD1RB_0RB1RF_0RA1RE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_0RC0RD_1LD1LB_0LB1LF_0LA1LE_0RB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat B C [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3039_20 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD0LC_1LE0LA_0LF1RA_1RA---_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD0RC_1RE0RA_0RF1LA_1LA---_1RB1RD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_3039_21 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD1RC_1LF1RB_0LF1RA_0RC0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD1LC_1RF1LB_0RF1LA_0LC0RF_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_3039_22 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD1RC_1LF1RB_1LD1RA_0RC0LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD1LC_1RF1LB_1RD1LA_0LC0RF_0LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3039_23 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LF0LD_1RA0LC_0LD0RA_1LA1LD_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC0LE_1RF0RD_1LA0RC_0RD0LA_1RA1RD_---0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_3039_24 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RD1LB_0LF1RC_1LD0RD_1LA0LA_0LB---") c0.
Proof. solve_becpos7_vm 5000%N 2%nat C C [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
