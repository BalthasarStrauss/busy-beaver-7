(* BEC7_2347.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2347) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2347_00 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1RF_1LE1RF_1RB0LE_0RG1RA_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD1LF_1RE1LF_1LB0RE_0LG1LA_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2347_01 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1RG_1LE1RG_---0LF_1RB0LF_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD1LG_1RE1LG_---0RF_1LB0RF_0LB1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2347_02 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1RG_1LE1RG_0RF0LE_0LA---_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD1LG_1RE1LG_0LF0RE_0RA---_0LB1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2347_03 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1RG_1LE1RG_1RF0LE_0RC---_0RB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD1LG_1RE1LG_1LF0RE_0LC---_0LB1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2347_04 : ~halts (TM_from_str "1RB0LC_0RC0RA_1RD0RG_1LE1RC_1LF0LE_0RB1LE_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LA_1LD0LG_1RE1LC_1RF0RE_0LB1RE_0RB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2347_05 : ~halts (TM_from_str "1RB0LC_0RC0RA_1RD0RG_1LE1RC_1LF0LE_0RB1LE_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LA_1LD0LG_1RE1LC_1RF0RE_0LB1RE_1LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=11 *)
Lemma bec7_2347_06 : ~halts (TM_from_str "1RB0LC_0RC0RB_1RD1LF_1LE0LG_1RA1LD_1LG---_0LE1LG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat G B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=11 *)
Lemma bec7_2347_07 : ~halts (TM_from_str "1RB0LC_0RC0RB_1RD1LF_1LE0LG_1RA1LD_1RG---_0LE1LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat G B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] G B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=2 qL=0 d1=10 *)
Lemma bec7_2347_08 : ~halts (TM_from_str "1RB0LC_0RC0RD_1RD1LC_0RE1LA_1LF0RD_1LG---_0LA1LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat C E [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=011 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=1111 *)
Lemma bec7_2347_12 : ~halts (TM_from_str "1RB0LC_0RC0RG_1RD1RF_1LE0LD_1RA1LD_1RA0RF_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC0LG_1LD1LF_1RE0RD_1LA1RD_1LA0LF_---0RA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat A D [1] [0] [0;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=1 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2347_16 : ~halts (TM_from_str "1RB0LC_0RC1LE_1RD1LG_0LB0RD_1LF---_1RA0LD_1LC0RB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=0 d1=100 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=001 *)
Lemma bec7_2347_18 : ~halts (TM_from_str "1RB0LC_0RC1RA_1LD0RA_0LE1LF_1RA1LC_1LB0RG_---1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LA_1RD0LA_0RE1RF_1LA1RC_1RB0LG_---1LF")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat A D [0] [1] [1;0;1] [0;0;1] [0;1;0] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_2347_19 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0RA_0LE0LF_1LB1LF_0LG0LC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LB_1RD0LA_0RE0RF_1RB1RF_0RG0RC_0LC---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B F [1] [1] [0;1;1] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1] [0;1;0] [0;0;1] [0;1] [1] [1] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=010 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_2347_23 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0RA_0LE1LE_1LB1LF_1LG0LC_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LB_1RD0LA_0RE1RE_1RB1RF_1RG0RC_0RE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B F [1] [1] [0;1;1] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1] [0;1;0] [0;0;1] [0;1] [1] [1] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=010 *)
