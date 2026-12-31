(* BEC7_2493.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2493) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2493_01 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LD0LB_1RE0LF_1LA0RE_1LG---_1RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LB_1RD0RB_1LE0RF_1RA0LE_1RG---_1LG0RD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E F [0] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;0] [1;1] [0] [0] E F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2493_02 : ~halts (TM_from_str "1RB0RA_1LC0RB_1LD0LB_1RE1LG_1LA0RF_---0RE_1RG0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LB_1RD0RB_1LE1RG_1RA0LF_---0LE_1LG0RD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E G [0] [1] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;0] [1;1] [0] [1] E G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2493_03 : ~halts (TM_from_str "1RB0RA_1LC0RC_0LE0LD_1LC1LF_1RA1LG_---1LE_1RD0LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat E A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] E A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=100 *)
Lemma bec7_2493_04 : ~halts (TM_from_str "1RB0RA_1LC0RC_1LG1RD_0LD0LE_1LB1LF_0LC---_1RA1LB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G A [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=11 *)
Lemma bec7_2493_05 : ~halts (TM_from_str "1RB0RA_1LC0RC_1RD0LB_---0RE_1LF1RA_1LG1LF_1RE0LF") c0.
Proof. solve_becpos7_vm 5000%N 5%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2493_06 : ~halts (TM_from_str "1RB0RA_1LC0RD_1LF0LD_0LE1LC_1RA---_1LA0LG_1RE1LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C A [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=100 *)
Lemma bec7_2493_07 : ~halts (TM_from_str "1RB0RA_1LC0RD_1RA0LD_0LE0LF_0RC1LG_1LD1LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LD_1LA0RD_0RE0RF_0LC1RG_1RD1RF_0RA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat B F [1] [0] [1;1;0] [1;0;0] [1;0;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0] [1;0;0] [1;0;1] [1;0;0;1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2493_08 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LD0LD_0LE1LD_1RF0RC_1RG---_1RC0RA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2493_09 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LD0LD_1LE1LD_1RF0RC_---1RG_1RC0RA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2493_10 : ~halts (TM_from_str "1RB0RA_1LC0RE_0RF0LD_1RA0LC_0LD0RG_1RD---_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LE_0LF0RD_1LA0RC_0RD0LG_1LD---_0RG0LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=00001 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2493_12 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LB_1RA1LC_0LF1LD_1LG---_0LD1LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] D A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=010 *)
Lemma bec7_2493_13 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA1LE_1LC0LF_0RG---_1RG0RC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C A [1] [0] [0;0;0] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;0] [1;1;1] [0;1] [1] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=010 *)
Lemma bec7_2493_14 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA1LE_1LC0RF_---1LG_1RG0RC") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C A [1] [0] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=010 *)
Lemma bec7_2493_15 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA1LE_1LC0RF_1RG0LF_0RC---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C A [1] [0] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=010 *)
Lemma bec7_2493_16 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA1LE_1LC0RF_1RG1LF_---0RC") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C A [1] [0] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=010 *)
Lemma bec7_2493_17 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA1LE_1LC1LF_0RF1RG_---0RC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C A [1] [0] [0;0;0] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;0] [1;1;1] [0;1] [1] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=010 *)
Lemma bec7_2493_18 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA1LE_1LC1RF_---0LG_0RC1RG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C A [1] [0] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2493_20 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_0LC1LB_1RB1RF_1RB1RG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LE_1LA0RD_0RC1RB_1LB1LF_1LB1LG_0RD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2493_23 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RF0LD_1RA0LC_0LD0RF_0LF0RG_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC0LE_1LF0RD_1LA0RC_0RD0LF_0RF0LG_1LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=1101 *)
