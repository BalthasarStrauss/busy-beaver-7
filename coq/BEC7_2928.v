(* BEC7_2928.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2928) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=0 d1=01 *)
Lemma bec7_2928_00 : ~halts (TM_from_str "1RB1RA_1LC---_1LE1RD_1LG0RC_1RF0LG_0RA0RD_0LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC---_1RE1LD_1RG0LC_1LF0RG_0LA0LD_0RE1RD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat C G [0] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [0;1] [0;1] [0] [0] C G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=2 qL=1 d1=01 *)
Lemma bec7_2928_01 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_1LG0RE_1RA1RF_1RE1LD_---0LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat B F [1] [1] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [1] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1010 *)
Lemma bec7_2928_02 : ~halts (TM_from_str "1RB1RA_1LC0LD_0LE0LD_1LC1RE_0RF0LC_0RA0RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RD_0RE0RD_1RC1LE_0LF0RC_0LA0LG_1LD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D D [1] [0] [0;0;1;0] [1;0;1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;0] [1;0;1;0] [0;0;1;1] [1] [1] [0] D D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2928_03 : ~halts (TM_from_str "1RB1RA_1LC0LE_---1LD_0RE1LE_1LG1RF_0RF0LD_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RE_---1RD_0LE1RE_1RG1LF_0LF0RD_0LA0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A E [1] [1] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2928_04 : ~halts (TM_from_str "1RB1RA_1LC0LE_---1LD_1LE0LF_0RA0RA_1LG0LF_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RE_---1RD_1RE0RF_0LA0LA_1RG0RF_0LE0RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2928_05 : ~halts (TM_from_str "1RB1RA_1LC0LE_---1LD_1LE0LF_0RA0RA_1LG0LF_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RE_---1RD_1RE0RF_0LA0LA_1RG0RF_1LE0RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2928_06 : ~halts (TM_from_str "1RB1RA_1LC0LF_---1LD_0LE0LD_0RF0LB_0RG0RA_0LA1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RF_---1RD_0RE0RD_0LF0RB_0LG0LA_0RA1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2928_07 : ~halts (TM_from_str "1RB1RA_1LC0LF_---1LD_0LE0LG_0RF0LB_1RF0RA_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RF_---1RD_0RE0RG_0LF0RB_1LF0LA_1RC0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2928_08 : ~halts (TM_from_str "1RB1RA_1LC0LF_---1LD_0RA0LE_0LF0LE_1LG0RA_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RF_---1RD_0LA0RE_0RF0RE_1RG0LA_1LF1RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2928_09 : ~halts (TM_from_str "1RB1RA_1LC0LF_---1LD_1LE0LG_0RF0LB_0RA0RA_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RF_---1RD_1RE0RG_0LF0RB_0LA0LA_0RD0RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A G [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2928_10 : ~halts (TM_from_str "1RB1RA_1LC0LF_---1LD_1LE0LG_0RF0LB_0RA0RA_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RF_---1RD_1RE0RG_0LF0RB_0LA0LA_0RD1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2928_11 : ~halts (TM_from_str "1RB1RA_1LC0LF_---1LD_1LE0LG_0RF0LB_0RG0RA_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RF_---1RD_1RE0RG_0LF0RB_0LG0LA_0RD0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2928_12 : ~halts (TM_from_str "1RB1RA_1LC0LF_---1LD_1LE0LG_0RF0LB_0RG0RA_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RF_---1RD_1RE0RG_0LF0RB_0LG0LA_0RD1LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A G [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2928_13 : ~halts (TM_from_str "1RB1RA_1LC0LF_---1LD_1LE0LG_0RF0LB_1LE0RA_0LD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RF_---1RD_1RE0RG_0LF0RB_1RE0LA_0RD0RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A G [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2928_14 : ~halts (TM_from_str "1RB1RA_1LC0LF_---1LD_1LE0LG_0RF0LB_1LE0RA_0LF0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RF_---1RD_1RE0RG_0LF0RB_1RE0LA_0RF0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2928_15 : ~halts (TM_from_str "1RB1RA_1LC0LF_---1LD_1RE0LD_0LB1LF_1LG0RA_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RF_---1RD_1LE0RD_0RB1RF_1RG0LA_0LF0RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=001 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2928_17 : ~halts (TM_from_str "1RB1RA_1LC0LF_0RA1LD_1LE0LD_0RF0LB_---0RG_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RF_0LA1RD_1RE0RD_0LF0RB_---0LG_0RC1RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2928_18 : ~halts (TM_from_str "1RB1RA_1LC0LF_1RF1LD_0LE0LG_0RC0LB_---0RA_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0RF_1LF1RD_0RE0RG_0LC0RB_---0LA_1RC0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2928_20 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RC0LD_0LE1LB_1RF1LC_0RF1RG_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2928_21 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RC0LD_0LE1LB_1RF1LC_0RF1RG_1RB---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E F [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;0] [1] [0] [0] E F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2928_22 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RC0LD_0LE1LG_1RF1LC_0RF1RA_1LC---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
