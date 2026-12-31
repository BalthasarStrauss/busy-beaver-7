(* BEC7_2926.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2926) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=111 *)
Lemma bec7_2926_00 : ~halts (TM_from_str "1RB1RA_0RC0RF_1LC1LD_1LE0LD_0RA1RG_---1RE_1RA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LF_1RC1RD_1RE0RD_0LA1LG_---1LE_1LA0RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat A D [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=111 *)
Lemma bec7_2926_01 : ~halts (TM_from_str "1RB1RA_0RC0RF_1LC1LD_1LE0LD_0RA1RG_---1RE_1RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LF_1RC1RD_1RE0RD_0LA1LG_---1LE_1LA1LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat A D [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2926_02 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD0RC_1RE0LD_1LF1RC_0RA0LE_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD0LC_1LE0RD_1RF1LC_0LA0RE_0LC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2926_03 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD0RD_1LE0RD_0RA1LF_0LB0LF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD0LD_1RE0LD_0LA1RF_0RB0RF_---0RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A F [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2926_04 : ~halts (TM_from_str "1RB1RA_0RC0RG_1LD0RD_1LE1LB_0RA1LF_0LB0LF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LG_1RD0LD_1RE1RB_0LA1RF_0RB0RF_---0RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A F [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=01101 *)
Lemma bec7_2926_05 : ~halts (TM_from_str "1RB1RA_0RC0RG_1RD1LF_0RE1LC_1LC---_1RA0LD_1RC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LG_1LD1RF_0LE1RC_1RC---_1LA0RD_1LC1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat A C [1] [1] [0;1;1;1;1] [0;1;1;0;1] [1;1;0;1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2926_06 : ~halts (TM_from_str "1RB1RA_0RC1LA_1LD0LG_1LE---_0LF0LE_0RG1LC_0RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1RA_1RD0RG_1RE---_0RF0RE_0LG1RC_0LB1RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2926_07 : ~halts (TM_from_str "1RB1RA_0RC1LA_1LD0LG_1LE---_0LF0LE_0RG1LC_0RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1RA_1RD0RG_1RE---_0RF0RE_0LG1RC_0LB1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2926_08 : ~halts (TM_from_str "1RB1RA_0RC1LA_1LD0RD_1LE0LG_0LF0LE_0RG0LC_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1RA_1RD0LD_1RE0RG_0RF0RE_0LG0RC_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2926_09 : ~halts (TM_from_str "1RB1RA_0RC1LB_1LD0RD_1LE0RG_0RA1LF_0LB0LF_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1RB_1RD0LD_1RE0LG_0LA1RF_0RB0RF_---1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A F [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=111 *)
Lemma bec7_2926_10 : ~halts (TM_from_str "1RB1RA_0RC1LB_1LD1RG_1LE---_1RD1LF_1RA0LF_1RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1RB_1RD1LG_1RE---_1LD1RF_1LA0RF_1LE0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A F [1] [0] [0;0;0] [1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;1] [1;1;1] [1;1;1] [1] [0] A F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=1000 *)
Lemma bec7_2926_11 : ~halts (TM_from_str "1RB1RA_0RC1RB_1RD---_1LE0RA_0LG0LF_0LE1LD_1RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LB_1LD---_1RE0LA_0RG0RF_0RE1RD_1LA0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D F [1] [0] [0;0;0;0] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;0;0] [0;1;0;1] [1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=1000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=0100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=1000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2926_15 : ~halts (TM_from_str "1RB1RA_0RC1RC_1LD0RD_1LE0RD_0RA1LF_0LG0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LC_1RD0LD_1RE0LD_0LA1RF_0RG0RF_0LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A F [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2926_16 : ~halts (TM_from_str "1RB1RA_0RC1RC_1LD0RD_1LE0RD_0RA1LF_1LG0LF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LC_1RD0LD_1RE0LD_0LA1RF_1RG0RF_1RE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A F [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2926_17 : ~halts (TM_from_str "1RB1RA_0RC1RC_1LD0RD_1LE1LB_0RA1LF_0LG0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LC_1RD0LD_1RE1RB_0LA1RF_0RG0RF_0LC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A F [1] [0] [0;0;0] [1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;1] [1;1;1] [1;1;1] [1] [0] A F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2926_18 : ~halts (TM_from_str "1RB1RA_0RC1RC_1LD0RD_1LE1LB_0RA1LF_1LG0LF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LC_1RD0LD_1RE1RB_0LA1RF_1RG0RF_1RE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A F [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2926_19 : ~halts (TM_from_str "1RB1RA_0RC1RC_1LD0RD_1LE1LG_0RA1LF_0LB0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LC_1RD0LD_1RE1RG_0LA1RF_0RB0RF_0LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A F [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2926_20 : ~halts (TM_from_str "1RB1RA_0RC1RC_1LD0RD_1LE1LG_0RA1LF_1LD0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LC_1RD0LD_1RE1RG_0LA1RF_1RD0RF_0LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A F [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2926_21 : ~halts (TM_from_str "1RB1RA_0RC1RC_1LD0RG_1LE---_0RA1LF_0LB0LF_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LC_1RD0LG_1RE---_0LA1RF_0RB0RF_1RE0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A F [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2926_22 : ~halts (TM_from_str "1RB1RA_0RC1RC_1LD0RG_1LE---_0RA1LF_0LB0LF_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LC_1RD0LG_1RE---_0LA1RF_0RB0RF_1RE1RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A F [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2926_23 : ~halts (TM_from_str "1RB1RA_0RC1RC_1LD0RG_1LE---_0RA1LF_0LB0LF_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LC_1RD0LG_1RE---_0LA1RF_0RB0RF_1LA0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A F [1] [0] [0;0;0] [1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;1] [1;1;1] [1;1;1] [1] [0] A F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2926_24 : ~halts (TM_from_str "1RB1RA_0RC1RC_1LD0RG_1LE---_0RA1LF_0LB0LF_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LC_1RD0LG_1RE---_0LA1RF_0RB0RF_1LA1RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A F [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.
