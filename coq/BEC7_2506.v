(* BEC7_2506.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2506) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2506_00 : ~halts (TM_from_str "1RB0RA_1RC0RA_1LD0LE_0LF0LC_1RC1LF_0LG1LE_1RA---") c0.
Proof. solve_becpos7_vm 5000%N 2%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2506_01 : ~halts (TM_from_str "1RB0RA_1RC0RA_1LD0LE_0LF0LC_1RC1LG_1RA---_0LF1LE") c0.
Proof. solve_becpos7_vm 5000%N 2%nat G A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2506_02 : ~halts (TM_from_str "1RB0RA_1RC0RA_1LD0LE_0RE0LC_1RC1LF_0LG1LE_1RA---") c0.
Proof. solve_becpos7_vm 5000%N 2%nat F A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=0010 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2506_05 : ~halts (TM_from_str "1RB0RA_1RC0RB_1RD---_0LE1LD_1RG0LF_1LC1LE_1RA0LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D A [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2506_06 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD0RD_0LF0RE_---0LC_1LG0LF_1RA1LF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F A [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2506_07 : ~halts (TM_from_str "1RB0RA_1RC0RD_1LB0RA_1LC0LE_0LF0LF_1LD1LG_0LD---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C A [1] [0] [1;1;0;0] [0;1;0;0] [1;0;0;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2506_08 : ~halts (TM_from_str "1RB0RA_1RC0RE_0RD0LC_1LE0RG_1LF0LD_1RA0LC_1LA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2506_09 : ~halts (TM_from_str "1RB0RA_1RC0RE_0RD0LC_1LE1RG_1LF0LD_1RA0LC_0RE---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2506_10 : ~halts (TM_from_str "1RB0RA_1RC0RE_0RD1LE_1LE---_1LF1LG_1RA0LC_1RF1RB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2506_11 : ~halts (TM_from_str "1RB0RA_1RC0RE_0RD1LE_1LE0RG_1LF0LD_1RA0LC_1LA---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2506_12 : ~halts (TM_from_str "1RB0RA_1RC0RE_0RD1LE_1LE1RG_1LF0LD_1RA0LC_0RE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2506_13 : ~halts (TM_from_str "1RB0RA_1RC0RE_0RD1LE_1LE1RG_1LF0LD_1RA0LC_1RF---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2506_14 : ~halts (TM_from_str "1RB0RA_1RC0RF_0LD1LG_1RA1LE_1LD0LB_0LG0RD_1LC---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2506_15 : ~halts (TM_from_str "1RB0RA_1RC0RF_0LD1LG_1RA1LE_1LD0LB_0LG1LD_1LC---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2506_16 : ~halts (TM_from_str "1RB0RA_1RC0RF_1RD0LE_1LC0RA_1LF0LE_1RG1LC_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LF_1LD0RE_1RC0LA_1RF0RE_1LG1RC_---0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [1] [0] [1;1;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [0;1;0;0] [1;0;1;1] [0;1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2506_17 : ~halts (TM_from_str "1RB0RA_1RC0RG_0LD1RA_0LE1LD_1LF0LE_1RA1LE_---0LC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E A [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2506_18 : ~halts (TM_from_str "1RB0RA_1RC0RG_0LD1RA_1RE1LD_1RA1LF_1LE0LF_---0LC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2506_19 : ~halts (TM_from_str "1RB0RA_1RC0RG_0RD---_1RE0RA_1LF0LG_0LB0LF_1LE0LB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F A [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2506_20 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LD1RA_1LE0LD_1RA0RF_0RE0LB_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LG_1RD1LA_1RE0RD_1LA0LF_0LE0RB_1LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat C D [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2506_21 : ~halts (TM_from_str "1RB0RA_1RC0RG_1RD0LE_1LC1LB_1RB1LF_1LE1RC_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LG_1LD0RE_1RC1RB_1LB1RF_1RE1LC_---1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C F [1] [1] [1;1;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [0;1;0;0] [1;1;0;1] [0;1] [1] [1] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2506_23 : ~halts (TM_from_str "1RB0RA_1RC0RG_1RD1RB_1LE1RA_0RC1LF_1LE0LF_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LG_1LD1LB_1RE1LA_0LC1RF_1RE0RF_0RA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat G F [0] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [0] [0] G F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2506_24 : ~halts (TM_from_str "1RB0RA_1RC1LA_0LD1LG_1RG0LE_0LC0RF_0RB---_1RF1LE") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E A [1] [0] [0;0;0] [0;1;1] [1;0;1] [0;1;1] 15000%N. Qed.
