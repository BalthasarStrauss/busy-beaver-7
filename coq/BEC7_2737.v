(* BEC7_2737.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2737) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=01 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2737_01 : ~halts (TM_from_str "1RB1LE_1LC1LF_---1LD_1LE0LD_0RB1RG_0RE0RA_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_---1RD_1RE0RD_0LB1LG_0LE0LA_1LF1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2737_02 : ~halts (TM_from_str "1RB1LE_1LC1LF_---1LD_1LE0LD_0RB1RG_0RE0RB_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_---1RD_1RE0RD_0LB1LG_0LE0LB_1LF1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2737_03 : ~halts (TM_from_str "1RB1LE_1LC1LF_---1LD_1LE0LD_0RB1RG_0RE0RE_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_---1RD_1RE0RD_0LB1LG_0LE0LE_1LF1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2737_04 : ~halts (TM_from_str "1RB1LE_1LC1LF_---1LD_1LE0LD_0RB1RG_0RE0RG_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RF_---1RD_1RE0RD_0LB1LG_0LE0LG_1LF1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2737_05 : ~halts (TM_from_str "1RB1LE_1LC1LG_---1LD_1LE0LD_1LF1RF_0RG1RA_0RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1RG_---1RD_1RE0RD_1RF1LF_0LG1LA_0LE0LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2737_06 : ~halts (TM_from_str "1RB1LE_1LC1RA_---0LD_0RE0LG_1RF0RB_0LB1RD_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_---0RD_0LE0RG_1LF0LB_0RB1LD_1LB0RD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2737_07 : ~halts (TM_from_str "1RB1LE_1LC1RA_---0LD_0RE0LG_1RF0RC_0LB1RD_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_---0RD_0LE0RG_1LF0LC_0RB1LD_1LB0RD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2737_08 : ~halts (TM_from_str "1RB1LE_1LC1RA_---0LD_0RE0LG_1RF0RC_1RB1RD_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_---0RD_0LE0RG_1LF0LC_1LB1LD_1LB0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2737_09 : ~halts (TM_from_str "1RB1LE_1LC1RA_---1LD_0LE0LE_1LF0RB_1LA0LG_0LA0LG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat A A [1] [1] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2737_10 : ~halts (TM_from_str "1RB1LE_1LC1RA_---1LD_0LE0RC_1LF0RB_1LA0LG_0LA0LG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat A A [1] [1] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2737_11 : ~halts (TM_from_str "1RB1LE_1LC1RA_---1LD_0RB0LE_1LF0RB_1LA0LG_0LA0LG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat A A [1] [1] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2737_12 : ~halts (TM_from_str "1RB1LE_1LC1RA_---1LD_0RB0LE_1LF0RC_1LA0LG_0LA0LG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat A A [1] [1] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2737_13 : ~halts (TM_from_str "1RB1LE_1LC1RA_---1LD_0RE0LE_1LF0RB_1LA0LG_0LA0LG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat A A [1] [1] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2737_14 : ~halts (TM_from_str "1RB1LE_1LC1RA_---1LD_1RA0LE_1LF0RB_1LA0LG_0LA0LG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat A A [1] [1] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2737_15 : ~halts (TM_from_str "1RB1LE_1LC1RA_---1LD_1RC0LE_1LF0RB_1LA0LG_0LA0LG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat A A [1] [1] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2737_16 : ~halts (TM_from_str "1RB1LE_1LC1RA_0LA0LD_0RE0LC_1RF0RE_0LB1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_0RA0RD_0LE0RC_1LF0LE_0RB1LG_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2737_17 : ~halts (TM_from_str "1RB1LE_1LC1RA_0LA0LD_0RE0LC_1RF0RE_1RB1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_0RA0RD_0LE0RC_1LF0LE_1LB1LG_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2737_18 : ~halts (TM_from_str "1RB1LE_1LC1RA_0LF0LD_0RE0LC_1RF0RE_1RB1RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_0RF0RD_0LE0RC_1LF0LE_1LB1LG_0LD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2737_19 : ~halts (TM_from_str "1RB1LE_1LC1RA_0RA0LD_1LB1RG_1LF0RE_0RD---_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_0LA0RD_1RB1LG_1RF0LE_0LD---_0RC0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2737_20 : ~halts (TM_from_str "1RB1LE_1LC1RA_0RA0LD_1LB1RG_1RF0RF_---0RG_0LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_0LA0RD_1RB1LG_1LF0LF_---0LG_0RC1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2737_21 : ~halts (TM_from_str "1RB1LE_1LC1RA_0RD0LC_1LE1RF_1LB0RG_---1RE_0RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_0LD0RC_1RE1LF_1RB0LG_---1LE_0LB1RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2737_22 : ~halts (TM_from_str "1RB1LE_1LC1RA_0RD0LC_1LE1RF_1LB0RG_---1RE_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_0LD0RC_1RE1LF_1RB0LG_---1LE_0LB1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2737_23 : ~halts (TM_from_str "1RB1LE_1LC1RA_0RG0LD_0LE0LC_1RF0RC_0LB1RD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_0LG0RD_0RE0RC_1LF0LC_0RB1LD_1LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2737_24 : ~halts (TM_from_str "1RB1LE_1LC1RA_0RG0LD_0LE0LC_1RF0RC_1RB1RD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LA_0LG0RD_0RE0RC_1LF0LC_1LB1LD_1LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
