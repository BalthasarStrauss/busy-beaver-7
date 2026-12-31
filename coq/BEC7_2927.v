(* BEC7_2927.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2927) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2927_00 : ~halts (TM_from_str "1RB1RA_0RC1RC_1LD0RG_1LE---_0RA1LF_1LD0LF_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LC_1RD0LG_1RE---_0LA1RF_1RD0RF_1RE0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A F [1] [0] [0;0;0] [1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;1] [1;1;1] [1;1;1] [1] [0] A F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2927_01 : ~halts (TM_from_str "1RB1RA_0RC1RC_1LD0RG_1LE---_0RA1LF_1LD0LF_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LC_1RD0LG_1RE---_0LA1RF_1RD0RF_1RE1RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A F [1] [0] [0;0;0] [1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;1] [1;1;1] [1;1;1] [1] [0] A F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2927_02 : ~halts (TM_from_str "1RB1RA_0RC1RC_1LD0RG_1LE---_0RA1LF_1LD0LF_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LC_1RD0LG_1RE---_0LA1RF_1RD0RF_1LA0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A F [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2927_03 : ~halts (TM_from_str "1RB1RA_0RC1RC_1LD0RG_1LE---_0RA1LF_1LD0LF_1RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LC_1RD0LG_1RE---_0LA1RF_1RD0RF_1LA1RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A F [1] [0] [0;0;0] [1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;1] [1;1;1] [1;1;1] [1] [0] A F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2927_04 : ~halts (TM_from_str "1RB1RA_0RC1RD_1LD0RD_1LE0RD_0RA1LF_0LG0LF_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LD_1RD0LD_1RE0LD_0LA1RF_0RG0RF_0LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A F [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2927_05 : ~halts (TM_from_str "1RB1RA_0RC1RD_1LD0RD_1LE0RD_0RA1LF_1LG0LF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LD_1RD0LD_1RE0LD_0LA1RF_1RG0RF_1RE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A F [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2927_06 : ~halts (TM_from_str "1RB1RA_0RC1RD_1LD0RD_1LE0RG_0RA1LF_0LB0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LD_1RD0LD_1RE0LG_0LA1RF_0RB0RF_---0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A F [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2927_07 : ~halts (TM_from_str "1RB1RA_0RC1RD_1LD0RD_1LE0RG_0RA1LF_0LB0LF_---1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LD_1RD0LD_1RE0LG_0LA1RF_0RB0RF_---1RB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A F [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2927_08 : ~halts (TM_from_str "1RB1RA_0RC1RD_1LD0RD_1LE0RG_0RA1LF_1LD0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LD_1RD0LD_1RE0LG_0LA1RF_1RD0RF_---0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A F [1] [0] [0;0;0] [1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;1] [1;1;1] [1;1;1] [1] [0] A F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=8 qL=1 d1=0101 *)
Lemma bec7_2927_09 : ~halts (TM_from_str "1RB1RA_0RC1RF_1RD0RG_1LD0LE_1LF1LF_0LA0LF_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LF_1LD0LG_1RD0RE_1RF1RF_0RA0RF_1LC---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 8%nat F F [1] [0] [0;0;0;0] [0;1;0;1] [1;1;1;1] [0;1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=010 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2927_11 : ~halts (TM_from_str "1RB1RA_0RC1RG_1LD0RD_1LE0RD_0RA1LF_0LB0LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LG_1RD0LD_1RE0LD_0LA1RF_0RB0RF_---0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A F [1] [0] [0;0;0] [1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;1] [1;1;1] [1;1;1] [1] [0] A F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2927_12 : ~halts (TM_from_str "1RB1RA_0RC1RG_1LD0RD_1LE0RD_0RA1LF_0LB0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LG_1RD0LD_1RE0LD_0LA1RF_0RB0RF_---0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A F [1] [0] [0;0;0] [1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;1] [1;1;1] [1;1;1] [1] [0] A F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2927_13 : ~halts (TM_from_str "1RB1RA_0RC1RG_1LD0RD_1LE1LB_0RA1LF_0LB0LF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LG_1RD0LD_1RE1RB_0LA1RF_0RB0RF_---0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A F [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2927_14 : ~halts (TM_from_str "1RB1RA_0RC1RG_1LD0RD_1LE1LB_0RA1LF_0LB0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LG_1RD0LD_1RE1RB_0LA1RF_0RB0RF_---0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A F [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2927_15 : ~halts (TM_from_str "1RB1RA_0RC1RG_1LD0RG_1LE---_0RA1LF_1LD0LF_1LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LG_1RD0LG_1RE---_0LA1RF_1RD0RF_1RE0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A F [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2927_16 : ~halts (TM_from_str "1RB1RA_0RC1RG_1LD0RG_1LE---_0RA1LF_1LD0LF_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LG_1RD0LG_1RE---_0LA1RF_1RD0RF_1LA0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A F [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2927_17 : ~halts (TM_from_str "1RB1RA_0RC1RG_1LD0RG_1LE0RD_0RA1LF_0LB0LF_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LG_1RD0LG_1RE0LD_0LA1RF_0RB0RF_---0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A F [1] [0] [0;0;0] [1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;1] [1;1;1] [1;1;1] [1] [0] A F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=1111 *)
Lemma bec7_2927_18 : ~halts (TM_from_str "1RB1RA_0RC1RG_1RD1RF_1LE0LD_1RA1LD_1RA0RF_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC1LG_1LD1LF_1RE0RD_1LA1RD_1LA0LF_---0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat A D [1] [0] [0;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1010 *)
Lemma bec7_2927_19 : ~halts (TM_from_str "1RB1RA_1LB0LC_1LD1RE_0LE0LC_0RF0LD_0RA0RG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RB0RC_1RD1LE_0RE0RC_0LF0RD_0LA0LG_1LC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C C [1] [0] [0;0;1;0] [1;0;1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;0] [1;0;1;0] [0;0;1;1] [1] [1] [0] C C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=1111 *)
Lemma bec7_2927_20 : ~halts (TM_from_str "1RB1RA_1LB1RC_---0RD_1RE1RG_1LF0LE_1RA1LE_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RB1LC_---0LD_1LE1LG_1RF0RE_1LA1RE_1LA0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat A E [1] [0] [0;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=01 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2927_22 : ~halts (TM_from_str "1RB1RA_1LC---_1LB1LD_1RE0LF_0RC0RF_0LG0RD_0LA1LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D F [1] [0] [1;1;0;0] [1;0;0;0] [1;0;0;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2927_23 : ~halts (TM_from_str "1RB1RA_1LC---_1LC1LD_1RE0LF_0RC0RF_0LG0RD_0LA1LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D F [1] [0] [1;1;0;0] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [1;0;0;0] [1;0;0;1] [1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2927_24 : ~halts (TM_from_str "1RB1RA_1LC---_1LE0RD_1LG1RC_1RA0LF_0RG0LE_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC---_1RE0LD_1RG1LC_1LA0RF_0LG0RE_1LD1RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
