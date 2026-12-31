(* BEC7_2439.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2439) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_2439_00 : ~halts (TM_from_str "1RB0LF_1RC0LE_1LD1RB_1RC1LE_1LF0RA_1LG---_1LD0LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G B [1] [1] [0;0;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] [1] [1] G B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=110 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2439_02 : ~halts (TM_from_str "1RB0LF_1RC0LF_1LC1RD_---0RE_1LA0RG_0LA1RE_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RF_1RC1LD_---0LE_1RA0LG_0RA1LE_1RF1LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat G A [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] G A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2439_03 : ~halts (TM_from_str "1RB0LF_1RC0LF_1LD1RG_0RE0LD_1RF0RG_0LB0RC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RF_1RD1LG_0LE0RD_1LF0LG_0RB0LC_1LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C D [1] [0] [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=0 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2439_06 : ~halts (TM_from_str "1RB0LF_1RC0LG_0RD0RC_1RE0RD_0LA1LE_1LD0LB_---1LC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=0 d1=10101 *)
Lemma bec7_2439_07 : ~halts (TM_from_str "1RB0LF_1RC0LG_0RD0RG_0LE---_1RF1LA_1RG1LE_1LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RG_0LD0LG_0RE---_1LF1RA_1LG1RE_1RE1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat G A [0] [1] [1;1;1;0;1] [1;0;1;0;1] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;1;0;1] [1;0;1;0;1] [1;1;1;1;0] [1] [0] [1] G A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=0 d1=001 *)
Lemma bec7_2439_09 : ~halts (TM_from_str "1RB0LF_1RC0LG_1LD0RF_0RA0LE_1LC1RD_0RB0LC_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0RG_1RD0LF_0LA0RE_1RC1LD_0LB0RC_1LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat F D [0] [1] [1;0;1] [0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;1] [0;0;1] [1;0;0] (@nil Sym) [0] [1] F D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2439_10 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD1RC_1LE0RE_1LA---_0LB0LG_1LF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD1LC_1RE0LE_1RA---_0RB0RG_1RF0RF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2439_11 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD1RC_1LE0RG_1LF0LE_0LB0LE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD1LC_1RE0LG_1RF0RE_0RB0RE_1RA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2439_12 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD1RC_1LE1RG_1LF0LE_0LB0LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD1LC_1RE1LG_1RF0RE_0RB0RE_0LA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2439_13 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RE_---1LE_0LG1RF_0RA0LD_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LE_---1RE_0RG1LF_0LA0RD_1LA1RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C E [1] [1] [0;0;0] [1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;0;0] [1;1;1] [1] [1] [1] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2439_14 : ~halts (TM_from_str "1RB0LF_1RC0RB_0LD0RB_---1LE_1LG1RA_0LA1LF_0LA0LD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2439_15 : ~halts (TM_from_str "1RB0LF_1RC0RB_0LD0RB_---1LE_1LG1RA_0LA1LF_0LA1LC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2439_16 : ~halts (TM_from_str "1RB0LF_1RC0RB_0LD0RB_---1LE_1LG1RA_0LA1LF_0RF0LD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2439_17 : ~halts (TM_from_str "1RB0LF_1RC0RB_0LD0RB_---1LE_1LG1RA_0LA1LF_0RF1LC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2439_18 : ~halts (TM_from_str "1RB0LF_1RC0RB_0LD1LA_0LG1LE_1LC1RE_1RE1LD_1LF---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=2 qL=0 d1=001 *)
Lemma bec7_2439_19 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0LE_1LE---_0LF0RA_1LG0LC_1LA1LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat F C [0] [1] [0;1;0] [0;0;1] [0;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;0] [0;0;1] [1;1;0] [0;0;1] [0] [1] F C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2439_20 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0RA_0LA1LE_0LC1LA_0LA1RG_0RF---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat A B [1] [0] [0;0;0] [1;0;0] [1;1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=0 d1=001 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=001 *)
Lemma bec7_2439_22 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD1RA_0LG0LE_1LA1LF_0RB1LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD1LA_0RG0RE_1RA1RF_0LB1RD_1RB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A D [1] [1] [1;0;1] [0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;1] [0;0;1] [1;1;1] (@nil Sym) [1] [1] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=001 *)
Lemma bec7_2439_23 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD1RA_0LG0LE_1LA1LF_1RB1LD_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD1LA_0RG0RE_1RA1RF_1LB1RD_1RB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A D [1] [1] [1;0;1] [0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;1] [0;0;1] [1;1;1] (@nil Sym) [1] [1] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=001 *)
Lemma bec7_2439_24 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD1RA_0LG0LE_1LA1LF_1RB1LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD1LA_0RG0RE_1RA1RF_1LB1RD_1LA---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A D [1] [1] [1;0;1] [0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;1] [0;0;1] [1;1;1] (@nil Sym) [1] [1] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
