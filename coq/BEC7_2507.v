(* BEC7_2507.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2507) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2507_00 : ~halts (TM_from_str "1RB0RA_1RC1LD_0LB0RA_0RC0LE_0LD0LF_1LG---_1LA0LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A A [1] [0] [1;1;0;0] [0;1;0;0] [1;0;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2507_01 : ~halts (TM_from_str "1RB0RA_1RC1LD_0LB0RA_0RC0LE_0LD0LF_1LG---_1LA1RB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A A [1] [0] [1;1;0;0] [0;1;0;0] [1;0;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=1000 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=1000 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1010 *)
Lemma bec7_2507_04 : ~halts (TM_from_str "1RB0RA_1RC1LD_0LB1LE_1LB0LC_---0LF_0LG0RG_1RA0RB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B A [1] [0] [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2507_05 : ~halts (TM_from_str "1RB0RA_1RC1LE_0LD1LF_1LG1LB_0LF---_0LC0RF_1RA1LD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2507_06 : ~halts (TM_from_str "1RB0RA_1RC1LE_0RD0RC_1LA0LF_1LB0LE_0LG---_0RA1LD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2507_07 : ~halts (TM_from_str "1RB0RA_1RC1LF_0RD---_1RE0LB_1LB1RA_0LG0RG_0RD0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1RF_0LD---_1LE0RB_1RB1LA_0RG0LG_0LD0RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D G [0] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [0] [0] D G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2507_08 : ~halts (TM_from_str "1RB0RA_1RC1LF_0RD0LG_1RE0LB_1LB1RA_0LC0RG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC1RF_0LD0RG_1LE0RB_1RB1LA_0RC0LG_---0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D C [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2507_09 : ~halts (TM_from_str "1RB0RA_1RC1LF_0RD1RA_0LE0LB_0LB---_1LG0LD_1LB0RB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2507_10 : ~halts (TM_from_str "1RB0RA_1RC1LF_0RD1RA_0LE0RD_0LB---_1LG0LD_1LB0RB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G A [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2507_11 : ~halts (TM_from_str "1RB0RA_1RC1LF_0RD1RA_1LE0LB_1RF---_1LG0LD_1LB0RB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G A [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] G A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2507_12 : ~halts (TM_from_str "1RB0RA_1RC1LF_1LD0RA_0RG0LE_0RB0LF_1LB0RG_---0LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2507_13 : ~halts (TM_from_str "1RB0RA_1RC1LG_0LD0RA_0LE1LD_0LF---_1LG0RD_1LB0RF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=7 qL=1 d1=111 *)
Lemma bec7_2507_14 : ~halts (TM_from_str "1RB0RA_1RC1LG_0LD1RF_1LE1LD_1LB1LF_---1RA_0LC0LG") c0.
Proof. solve_becpos7_vm 5000%N 7%nat D A [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=11 *)
Lemma bec7_2507_15 : ~halts (TM_from_str "1RB0RA_1RC1LG_0RD1RA_0LE1RD_1RF1LF_1LB1LF_---0LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat F A [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2507_16 : ~halts (TM_from_str "1RB0RA_1RC1LG_1LD0RA_---0LE_1LB1LF_0LB0LD_1LB1RF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G A [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2507_17 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0LE_1LF0LE_1LD1LC_1RA0LG_0RE---") c0.
Proof. solve_becpos7_vm 5000%N 2%nat F A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2507_18 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0LE_1RB1LE_1LF1LC_1RA1LG_0RD---") c0.
Proof. solve_becpos7_vm 5000%N 2%nat F A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2507_19 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD0LG_1RA1LE_1LD1LF_0LC0LF_---1LA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E A [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2507_20 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD1LD_1LG0LE_0RC1LF_1LC---_1RA1LD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2507_21 : ~halts (TM_from_str "1RB0RA_1RC1RA_0LD1LD_1LG0LE_1LG1LF_1LC---_1RA1LD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2507_22 : ~halts (TM_from_str "1RB0RA_1RC1RA_1RD0LD_1LE1LC_1LF1RC_1RA0LG_0RD---") c0.
Proof. solve_becpos7_vm 5000%N 2%nat F A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2507_23 : ~halts (TM_from_str "1RB0RA_1RC1RB_1RD1LE_0LC0RA_1LC0LF_0LG0LD_0RC---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2507_24 : ~halts (TM_from_str "1RB0RA_1RC1RB_1RD1LE_0LC0RA_1LC0LF_1LG0LD_0RC---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E A [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [1] [0] E A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
