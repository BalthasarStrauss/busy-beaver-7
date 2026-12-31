(* BEC7_2647.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2647) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2647_01 : ~halts (TM_from_str "1RB1LA_0RC1LG_1LD0RF_1LE---_0LG1LB_0RC1LG_0LA1RC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat A F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] A F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2647_03 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD0RG_1LE0LD_0RF0LD_---1RA_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD0LG_1RE0RD_0LF0RD_---1LA_0LA0LE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=0 d1=10 *)
Lemma bec7_2647_04 : ~halts (TM_from_str "1RB1LA_0RC1RE_1LD0RF_1RA1RD_---1RC_1LG1RF_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LE_1RD0LF_1LA1LD_---1LC_1RG1LF_0RG0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat F G [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;0] [1] [0] [0] F G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2647_05 : ~halts (TM_from_str "1RB1LA_0RC1RE_1RD---_0RE0LA_1LF0LD_1LG0RB_1LA1LD") c0.
Proof. solve_becpos7_vm 5000%N 1%nat A E [1] [1] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2647_06 : ~halts (TM_from_str "1RB1LA_0RC1RE_1RD---_0RE0LA_1LF0LD_1LG0RB_1RA1LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat A E [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;0] [1] [1] [1] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2647_08 : ~halts (TM_from_str "1RB1LA_0RC1RF_1LD0RA_1LE---_1RB0LE_1RA0RG_0LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LF_1RD0LA_1RE---_1LB0RE_1LA0LG_0RF1LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2647_09 : ~halts (TM_from_str "1RB1LA_0RC1RF_1LD0RA_1LE---_1RB0LE_1RE0RG_0LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LF_1RD0LA_1RE---_1LB0RE_1LE0LG_0RF1LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B E [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=10 *)
Lemma bec7_2647_10 : ~halts (TM_from_str "1RB1LA_0RC1RG_1LD1RC_0LD0RE_1LF0RC_1RA1RF_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_0LC1LG_1RD1LC_0RD0LE_1RF0LC_1LA1LF_---1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat C D [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=10 *)
Lemma bec7_2647_11 : ~halts (TM_from_str "1RB1LA_1LA0RC_1RD1RC_1LE1RF_0LE0LA_0LF0RG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA0LC_1LD1LC_1RE1LF_0RE0RA_0RF0LG_0LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat D E [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2647_12 : ~halts (TM_from_str "1RB1LA_1LA0RC_1RG1LD_1RE0LD_0LC0RF_0RE0LE_1RB---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2647_13 : ~halts (TM_from_str "1RB1LA_1LA1RC_0LA0RD_1LE1RD_0LF0RC_0LE1RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA1LC_0RA0LD_1RE1LD_0RF0LC_0RE1LG_1LF---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D F [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;0] [1] [0] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=2 qL=0 d1=001 *)
Lemma bec7_2647_15 : ~halts (TM_from_str "1RB1LA_1LA1RC_0RA1RD_1RB1LE_---0LF_0LG1LE_1LC0RC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat F B [0] [1] [0;1;1] [0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1] [0;0;1] [1;0;0] (@nil Sym) [0] [1] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2647_16 : ~halts (TM_from_str "1RB1LA_1LA1RC_0RF0RD_0LE0LD_1RC1LD_1RG0RC_1RB---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D C [1] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [0;1] [0;1] [1] [0] D C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2647_17 : ~halts (TM_from_str "1RB1LA_1LA1RC_1LB0RD_1LE1RD_0LF0RC_0LE1RG_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RA1LC_1RB0LD_1RE1LD_0RF0LC_0RE1LG_1LF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 1%nat D F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2647_18 : ~halts (TM_from_str "1RB1LA_1LB0LC_1RD0LF_0RD0RE_1LE0LA_1RD1LG_0RA---") c0.
Proof. solve_becpos7_vm 5000%N 1%nat F D [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2647_19 : ~halts (TM_from_str "1RB1LA_1LB0LC_1RD0LF_0RD0RE_1LE0LA_1RD1LG_1RB---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat F D [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;0] [1] [0] [0] F D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2647_20 : ~halts (TM_from_str "1RB1LA_1LB0LC_1RD0LG_0RE---_0RD0RF_1LF0LA_1RE1LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat G D [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;0] [1] [0] [0] G D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2647_21 : ~halts (TM_from_str "1RB1LA_1LC0LC_0LG1LD_1RE0LA_1LB0RF_1RD0RE_---1LF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=1010 *)
Lemma bec7_2647_22 : ~halts (TM_from_str "1RB1LA_1LC0LD_1LA1LB_---1LE_1RF0LF_0LG0RF_0RE1LB") c0.
Proof. solve_becpos7_vm 5000%N 6%nat C F [1] [0] [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2647_23 : ~halts (TM_from_str "1RB1LA_1LC0LF_1LB1LD_1RE0LA_0RB0RE_1LD0LG_0RD---") c0.
Proof. solve_becpos7_vm 5000%N 1%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2647_24 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LE0LD_0LC0RE_1RC1LF_1LG---_0RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RA_1RC0LA_1RE0RD_0RC0LE_1LC1RF_1RG---_0LA1RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
