(* BEC7_2550.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2550) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=111 *)
Lemma bec7_2550_02 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RA1LD_1LE0LG_0LC---_0RA1LF_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LF_1LA1RD_1RE0RG_0RC---_0LA1RF_0LA0RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D E [0] [1] [1;0;1] [1;1;1] [0;1;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=1111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=01 *)
Lemma bec7_2550_04 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LC1LD_0LE1LF_1RF---_1RA0LB_0RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LG_0RC1RD_0RE1RF_1LF---_1LA0RB_0LB0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G C [0] [0] [0;0] [0;1] [0;0] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2550_05 : ~halts (TM_from_str "1RB0RD_1LC0RG_0LC1RD_0LF1RE_0RB1RC_1RA1LF_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LG_0RC1LD_0RF1LE_0LB1LC_1LA1RF_0LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat B C [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;0] [1] [0] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=0 d1=001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2550_09 : ~halts (TM_from_str "1RB0RD_1LC0RG_0RE0LD_0LC0LG_0RF---_1RA0RC_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LG_0LE0RD_0RC0RG_0LF---_1LA0LC_1LB1LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2550_10 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RA0LB_1RE1RF_1RC1LF_0LC0RA_0LF---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2550_11 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RA1LB_0LF0RE_1RC1RF_0LC1LA_---0LB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2550_12 : ~halts (TM_from_str "1RB0RD_1LC1LF_0RA0RA_1RE0RF_0LB1RA_1LE0RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RF_0LA0LA_1LE0LF_0RB1LA_1RE0LG_---0RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat A F [1] [1] [0;1;1;0] [0;0;1;0] [1;0;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=010 *)
Lemma bec7_2550_13 : ~halts (TM_from_str "1RB0RD_1LC1LF_1RA0LB_1RE1RA_---1RF_1LC1RG_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RF_1LA0RB_1LE1LA_---1LF_1RC1LG_0RD0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A F [1] [1] [0;1;1] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1] [0;1;0] [0;1;1] [0;1] [1] [1] A F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=010 *)
Lemma bec7_2550_14 : ~halts (TM_from_str "1RB0RD_1LC1LF_1RA0LB_1RE1RA_---1RF_1LC1RG_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RF_1LA0RB_1LE1LA_---1LF_1RC1LG_1RE0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A F [1] [1] [0;1;1] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1] [0;1;0] [0;1;1] [0;1] [1] [1] A F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=010 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2550_17 : ~halts (TM_from_str "1RB0RD_1LC1LF_1RC0RA_1RE0RF_0LB1RA_1LE1RG_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RF_1LC0LA_1LE0LF_0RB1LA_1RE1LG_---0RB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A F [1] [1] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;0;1] (@nil Sym) [1] [1] A F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2550_18 : ~halts (TM_from_str "1RB0RD_1LC1RA_---1RD_0RG1LE_0RD0LF_1RA0LE_1LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LA_---1LD_0LG1RE_0LD0RF_1LA0RE_1RA1LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2550_19 : ~halts (TM_from_str "1RB0RD_1LC1RA_0LD1LC_0LE1LC_0RF0LF_0RA1LG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LA_0RD1RC_0RE1RC_0LF0RF_0LA1RG_0LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A C [1] [1] [1;1] [0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1] [0;1] [1;1] (@nil Sym) [1] [1] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2550_20 : ~halts (TM_from_str "1RB0RD_1LC1RA_0LD1LC_1LE1LC_0RE0LF_0RG0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LA_0RD1RC_1RE1RC_0LE0RF_0LG0RG_0LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A C [1] [1] [1;1] [0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1] [0;1] [1;1] (@nil Sym) [1] [1] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2550_21 : ~halts (TM_from_str "1RB0RD_1LC1RA_0LD1LC_1LE1LC_0RF0LG_0RA0LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LA_0RD1RC_1RE1RC_0LF0RG_0LA0RE_---0RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A C [1] [1] [1;1] [0;1] [1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2550_22 : ~halts (TM_from_str "1RB0RD_1LC1RA_0LD1LC_1LE1LC_0RF1LG_0LD0RA_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LA_0RD1RC_1RE1RC_0LF1RG_0RD0LA_---1RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A C [1] [1] [1;1] [0;1] [1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2550_23 : ~halts (TM_from_str "1RB0RD_1LC1RA_0LD1LC_1LE1LC_0RF1LG_0RC0RA_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LA_0RD1RC_1RE1RC_0LF1RG_0LC0LA_---1RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A C [1] [1] [1;1] [0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1] [0;1] [1;1] (@nil Sym) [1] [1] A C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2550_24 : ~halts (TM_from_str "1RB0RD_1LC1RA_0LD1LC_1LE1LC_0RF1LG_0RD0RA_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LA_0RD1RC_1RE1RC_0LF1RG_0LD0LA_---1RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A C [1] [1] [1;1] [0;1] [1;1] (@nil Sym) 15000%N. Qed.
