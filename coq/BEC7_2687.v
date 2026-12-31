(* BEC7_2687.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2687) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=01 *)
Lemma bec7_2687_00 : ~halts (TM_from_str "1RB1LC_1RC1RG_1LD0RE_0RF0LE_0LA0LD_1LG---_0RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LG_1RD0LE_0LF0RE_0RA0RD_1RG---_0LB0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E D [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=01 *)
Lemma bec7_2687_01 : ~halts (TM_from_str "1RB1LC_1RC1RG_1LD0RE_0RF0LE_0LA0LD_1RG---_0RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LG_1RD0LE_0LF0RE_0RA0RD_1LG---_0LB0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E D [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2687_02 : ~halts (TM_from_str "1RB1LC_1RC1RG_1LD0RF_0RF0LE_1LC0LE_0LA0RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LG_1RD0LF_0LF0RE_1RC0RE_0RA0LB_1LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2687_03 : ~halts (TM_from_str "1RB1LC_1RC1RG_1LD0RF_0RF0LE_1RF0LE_0LA0RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LG_1RD0LF_0LF0RE_1LF0RE_0RA0LB_1LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2687_04 : ~halts (TM_from_str "1RB1LC_1RC1RG_1LD0RF_1RA0LE_1LC0LE_0LA0RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LG_1RD0LF_1LA0RE_1RC0RE_0RA0LB_1LF---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2687_05 : ~halts (TM_from_str "1RB1LC_1RC1RG_1LD0RF_1RA0LE_1RF0LE_0LA0RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LG_1RD0LF_1LA0RE_1LF0RE_0RA0LB_1LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2687_06 : ~halts (TM_from_str "1RB1LC_1RC1RG_1LD0RF_1RE0LD_0LA1LC_0LA0RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LG_1RD0LF_1LE0RD_0RA1RC_0RA0LB_1LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2687_07 : ~halts (TM_from_str "1RB1LC_1RC1RG_1LD0RF_1RE0LD_0LE1LC_0LA0RB_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LG_1RD0LF_1LE0RD_0RE1RC_0RA0LB_1LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=0 d1=0101 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2687_10 : ~halts (TM_from_str "1RB1LC_1RC1RG_1LD0RG_0RF1LE_0LD0LE_0LG---_0RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LG_1RD0LG_0LF1RE_0RD0RE_0RG---_0LA0LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G E [1] [1] [0;1] [1;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1] [1;1] [0;1] [1] [1] [1] G E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2687_11 : ~halts (TM_from_str "1RB1LC_1RC1RG_1LD0RG_0RF1LE_0LD0LE_1RB---_0RA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1LC1LG_1RD0LG_0LF1RE_0RD0RE_1LB---_0LA0LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G E [1] [1] [0;1] [1;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1] [1;1] [0;1] [1] [1] [1] G E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2687_13 : ~halts (TM_from_str "1RB1LD_0LB0RC_1LD0RG_1LE---_0LF0LA_1RA0LF_0RB1RG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat E C [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;0;1] [1;1] [1] [0] E C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2687_14 : ~halts (TM_from_str "1RB1LD_0LB1LC_1RD0LF_1LF0RE_1RC0RD_1RG0LA_1LB---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2687_15 : ~halts (TM_from_str "1RB1LD_0LB1LC_1RD0LF_1LF0RE_1RC0RE_1RG0LA_1LB---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=011 *)
Lemma bec7_2687_17 : ~halts (TM_from_str "1RB1LD_0LB1RC_0LA0RF_1LE0LG_1LA1LA_1RC0RF_0LD---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D F [1] [0] [0;0;0] [0;1;1] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;1] [1;1;1] [0;1;1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=011 *)
Lemma bec7_2687_18 : ~halts (TM_from_str "1RB1LD_0LC0LC_0RD0LD_1LE0RD_1LF---_0LG1LB_1RG1RA") c0.
Proof. solve_becpos7_vm 5000%N 5%nat C D [0] [0] [0;0;0] [0;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2687_20 : ~halts (TM_from_str "1RB1LD_0LC0RB_0RD0LD_1LE0RG_0LF1LE_1RA1LA_---1LB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2687_21 : ~halts (TM_from_str "1RB1LD_0LC0RB_0RD1LD_0LE1LD_1RA0LF_---1LG_1LE---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2687_22 : ~halts (TM_from_str "1RB1LD_0LC0RB_0RD1RD_1LE0LG_0LF0RA_1RA1LA_---0LB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2687_23 : ~halts (TM_from_str "1RB1LD_0LC0RB_0RF1LD_0LE1LD_1RA0LF_0LE1LG_1LE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=111 *)
