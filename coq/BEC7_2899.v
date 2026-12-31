(* BEC7_2899.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2899) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2899_00 : ~halts (TM_from_str "1RB1LF_1RC1RD_0LD---_1RE1LD_0LB1RA_1RG0LF_1LA0RG") c0.
Proof. solve_becpos7_vm 5000%N 1%nat F G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2899_01 : ~halts (TM_from_str "1RB1LF_1RC1RD_0LD---_1RE1LD_1RE1RA_1RG0LF_1LA0RG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat F G [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] F G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2899_02 : ~halts (TM_from_str "1RB1LF_1RC1RD_1LD---_0LE1LE_0RF0LB_0RG1RF_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LD_1RD---_0RE1RE_0LF0RB_0LG1LF_0RB0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=01 *)
Lemma bec7_2899_05 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LC0LD_0LA1LA_0RB0RE_1LG0RC_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LE_1RC0RD_0RA1RA_0LB0LE_1RG0LC_---1RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B A [0] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [0] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=01 *)
Lemma bec7_2899_06 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LC0LD_0LA1LA_0RB0RG_1LA0RC_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LE_1RC0RD_0RA1RA_0LB0LG_1RA0LC_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B A [0] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2899_07 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RE_1LE0LB_0LA0RE_1LD0LG_---0LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F E [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2899_10 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD1LB_1LE0LB_0LA0RE_1LD0LG_---0LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F E [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2899_11 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD1LE_0LB0RD_1LC0LA_0LC0LG_---0LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2899_12 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD1LE_0LB0RD_1LC0LA_0LG0LF_1RD---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2899_13 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD1LE_0LB0RD_1LC0LA_0LG0LF_1RE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=100 *)
Lemma bec7_2899_14 : ~halts (TM_from_str "1RB1LF_1RC1RF_1RD1RA_1LE---_1LA1LF_0RC0RG_0RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LF_1LD1LA_1RE---_1RA1RF_0LC0LG_0LE0RD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat F F [1] [1] [1;1;0] [1;0;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0] [1;0;0] [1;0;1] (@nil Sym) [1] [1] F F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2899_15 : ~halts (TM_from_str "1RB1LF_1RC1RG_0LC0RD_0LE0RE_0LF---_1LA0LB_0RB1RG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat F G [1] [1] [1;1] [0;1] [1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=01 *)
Lemma bec7_2899_16 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LC0LD_0LA0LE_0RF---_1LA0RC_0RB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LG_1RC0RD_0RA0RE_0LF---_1RA0LC_0LB0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B A [0] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [0] [0] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2899_18 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD---_1RE0LD_1LA0RB_1LD0RD_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD---_1LE0RD_1RA0LB_1RD0LD_1RD0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2899_19 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD---_1RE0LD_1LA0RB_1LD1LF_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC1LG_1LD---_1LE0RD_1RA0LB_1RD1RF_1RD0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat G D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2899_20 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD1LE_0LC0RA_1LC0LF_0RD0LD_0LF---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2899_21 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD1LE_0LC0RA_1LC0LF_0RD0LD_1RC---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2899_22 : ~halts (TM_from_str "1RB1LF_1RC1RG_1RD1LE_0LC0RA_1LC0LF_0RD0LD_1RF---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat C A [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=11 *)
Lemma bec7_2899_23 : ~halts (TM_from_str "1RB1LG_0LB0RC_1LD0RE_1LA0RF_0LE1LF_1RD0RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RB0LC_1RD0LE_1RA0LF_0RE1RF_1LD0LD_0RB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat F B [0] [0] [0;0] [1;1] [0;0] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2899_24 : ~halts (TM_from_str "1RB1LG_0LB1RC_1RD---_1RE1LF_0LD0RA_1LD0LG_0RE0LE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
