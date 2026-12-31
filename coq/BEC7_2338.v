(* BEC7_2338.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2338) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=100 *)
Lemma bec7_2338_00 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LD1LB_1RE1RF_1LD---_0RA1RD_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0RD1RB_1LE1LF_1RD---_0LA1LD_0LA0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat B B [1] [1] [1;0;1] [1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;1] [1;0;0] [0;0;1] [1] [1] [1] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=100 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=100 *)
Lemma bec7_2338_02 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LD1LB_1RE1RF_1LD---_0RA1RD_0RA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0RD1RB_1LE1LF_1RD---_0LA1LD_0LA1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat B B [1] [1] [1;0;1] [1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;1] [1;0;0] [0;0;1] [1] [1] [1] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=100 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=100 *)
Lemma bec7_2338_04 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LD1LB_1RE1RF_1RD---_0RA1RD_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0RD1RB_1LE1LF_1LD---_0LA1LD_0LA0RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat B B [1] [1] [1;0;1] [1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;1] [1;0;0] [0;0;1] [1] [1] [1] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=00001 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=00001 *)
Lemma bec7_2338_06 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LE0LD_1LC0LB_0RF0LA_1RA0RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0RE0RD_1RC0RB_0LF0RA_1LA0LF_1LE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G C [0] [1] [0;1;0;0;1] [0;0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;0;0;1] [0;0;0;0;1] [1;1;0;1;0] (@nil Sym) [0] [1] G C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=00001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=00001 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=00001 *)
Lemma bec7_2338_09 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LE1LD_0RA1LF_0RF0LA_1RA0RC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0RE1RD_0LA1RF_0LF0RA_1LA0LC_1LE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G C [0] [1] [0;1;0;0;1] [0;0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;0;0;1] [0;0;0;0;1] [1;1;0;1;0] (@nil Sym) [0] [1] G C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=00001 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=00001 *)
Lemma bec7_2338_11 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LE1LD_0RA1RE_0RF0LA_1RA0RC_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_0RE1RD_0LA1LE_0LF0RA_1LA0LC_1LE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G C [0] [1] [0;1;0;0;1] [0;0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;0;0;1] [0;0;0;0;1] [1;1;0;1;0] (@nil Sym) [0] [1] G C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=00001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10000 *)
Lemma bec7_2338_13 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LD0LC_0LE0LC_0RF0LA_1RA0RD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RD0RC_0RE0RC_0LF0RA_1LA0LD_1LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B C [1] [0] [1;0;1;0;0] [1;0;0;0;0] [1;0;1;0;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=10000 *)
Lemma bec7_2338_14 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LD0LC_0LE0LC_0RF0LA_1RA0RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RD0RC_0RE0RC_0LF0RA_1LA0LF_1LE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B C [1] [0] [1;0;1;0;0] [1;0;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;1;0;0] [1;0;0;0;0] [1;0;1;0;1] [1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10000 *)
Lemma bec7_2338_15 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LD0LC_0LE0RE_0RF0LA_1RA0RD_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RD0RC_0RE0LE_0LF0RA_1LA0LD_1LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B C [1] [0] [1;0;1;0;0] [1;0;0;0;0] [1;0;1;0;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10000 *)
Lemma bec7_2338_16 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LD0LC_0LE0RE_0RF0LA_1RA0RF_1RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RD0RC_0RE0LE_0LF0RA_1LA0LF_1LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B C [1] [0] [1;0;1;0;0] [1;0;0;0;0] [1;0;1;0;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=100 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=2 qL=1 d1=100 *)
Lemma bec7_2338_18 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LD1LB_1RE1RG_---1RF_0LD1RF_0RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RD1RB_1LE1LG_---1LF_0RD1LF_0LA0RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat B B [1] [1] [1;0;1] [1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;1] [1;0;0] [0;0;1] [1] [1] [1] B B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=1 qL=0 d1=0100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2338_20 : ~halts (TM_from_str "1RB0LB_1LC1LD_1RC0LB_0LE0RB_1RF0LD_0RF1RG_0RA---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2338_21 : ~halts (TM_from_str "1RB0LB_1LC1LE_---0LD_0RA0LA_1RG1LF_1LE1RA_1RA0RG") c0.
Proof. solve_becpos7_vm 5000%N 2%nat E G [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2338_22 : ~halts (TM_from_str "1RB0LB_1LC1LF_---1LD_1RE0RE_1LB1RD_0LG1RA_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1RF_---1RD_1LE0LE_1RB1LD_0RG1LA_0RA0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat E F [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2338_23 : ~halts (TM_from_str "1RB0LB_1LC1RA_1RG1LD_1LE0RF_1RB0LE_0LC1RC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LA_1LG1RD_1RE0LF_1LB0RE_0RC1LC_1LD---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D E [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=10 *)
Lemma bec7_2338_24 : ~halts (TM_from_str "1RB0LB_1LC1RA_1RG1LD_1LE0RF_1RB0LE_0LF1RC_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC1LA_1LG1RD_1RE0LF_1LB0RE_0RF1LC_1LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 5%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
