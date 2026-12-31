(* BEC7_2749.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2749) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2749_00 : ~halts (TM_from_str "1RB1LE_1RC1RA_1RD0RC_0LA1RF_1LG1LD_0LE1LB_0LF---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=10000 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2749_02 : ~halts (TM_from_str "1RB1LE_1RC1RB_1RD0RF_1LA0RC_0RG1LD_---0LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LB_1LD0LF_1RA0LC_0LG1RD_---0RB_0RA0RG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D E [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [1] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2749_03 : ~halts (TM_from_str "1RB1LE_1RC1RB_1RD0RF_1LA0RC_1RF1LD_---0LG_1RC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LB_1LD0LF_1RA0LC_1LF1RD_---0RG_1LC0RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D E [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [1] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2749_04 : ~halts (TM_from_str "1RB1LE_1RC1RB_1RD1RF_1LA0RC_0RF1LD_---0LG_0LA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LB_1LD1LF_1RA0LC_0LF1RD_---0RG_0RA1LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D E [1] [1] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [1] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2749_06 : ~halts (TM_from_str "1RB1LE_1RC1RC_0LD0RA_1LG0LE_0RC1LF_0LG---_1RC1LD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G A [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2749_07 : ~halts (TM_from_str "1RB1LE_1RC1RC_0LD0RC_0RA0LE_1LG1LF_0LG---_1RC1LD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G C [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2749_08 : ~halts (TM_from_str "1RB1LE_1RC1RC_1RD0RC_0LA1RA_1LF1LD_0LG---_0LE0LB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=1100 *)
Lemma bec7_2749_09 : ~halts (TM_from_str "1RB1LE_1RC1RD_0LC0RD_0RE0RC_1LF1LA_1LG---_0LA1LA") c0.
Proof. solve_becpos7_vm 5000%N 6%nat G D [1] [0] [0;0;0;0] [1;1;0;0] [1;1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=1000 *)
Lemma bec7_2749_10 : ~halts (TM_from_str "1RB1LE_1RC1RD_0RD---_1LA1RB_0LF1RF_1LG0LA_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LD_0LD---_1RA1LB_0RF1LF_1RG0RA_1LE0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D E [1] [1] [0;0;0;0] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;0;0] [1;1;1;1] [1] [1] [1] D E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=0 d1=01 *)
Lemma bec7_2749_11 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD0RE_0RF0LE_0LA0LD_1RG0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LD_1RD0LE_0LF0RE_0RA0RD_1LG0LD_1LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E D [0] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;1] [0;1] [0] [0] E D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2749_12 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD0RF_0LG0LA_1LB1RD_0LA0RB_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LD_1RD0LF_0RG0RA_1RB1LD_0RA0LB_---1RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F E [0] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2749_14 : ~halts (TM_from_str "1RB1LE_1RC1RD_1LD1RB_0RF0LE_0LA0LD_1RG0RD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LD_1RD1LB_0LF0RE_0RA0RD_1LG0LD_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat C E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2749_15 : ~halts (TM_from_str "1RB1LE_1RC1RD_1RD0RC_0LA1RA_1LF1LD_0LG---_0LB0RB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=0 d1=010 *)
Lemma bec7_2749_16 : ~halts (TM_from_str "1RB1LE_1RC1RE_0LD---_1LA1LE_0RG0RF_0RD0LG_1LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LE_0RD---_1RA1RE_0LG0LF_0LD0RG_1RD1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D D [0] [1] [0;1;1] [0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1] [0;1;0] [0;1;1] (@nil Sym) [0] [1] D D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2749_17 : ~halts (TM_from_str "1RB1LE_1RC1RE_1RD0RC_0LA1RA_1LF1LD_0LG---_0LE1LB") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2749_19 : ~halts (TM_from_str "1RB1LE_1RC1RE_1RD0RG_1LA1RA_1LD0RF_0RC0LE_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LE_1LD0LG_1RA1LA_1RD0LF_0LC0RE_---1LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [1] [0;0;0;0] [0;0;1;0] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2749_20 : ~halts (TM_from_str "1RB1LE_1RC1RF_0LD1RG_0LB0LE_1LA0LB_0RB1RF_---1RD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E F [1] [1] [1;1] [0;1] [1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2749_21 : ~halts (TM_from_str "1RB1LE_1RC1RF_0LD1RG_0LF0LE_1LA0LB_0RB1RF_---1RD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E F [1] [1] [1;1] [0;1] [1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2749_22 : ~halts (TM_from_str "1RB1LE_1RC1RF_0LD1RG_0RB0LE_1LA0LB_0LG1RF_---1RD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E F [1] [1] [1;1] [0;1] [1;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=01 *)
Lemma bec7_2749_23 : ~halts (TM_from_str "1RB1LE_1RC1RF_0LD1RG_0RB0LE_1LA0LB_0RB1RF_---1RD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E F [1] [1] [1;1] [0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1] [0;1] [1;1] (@nil Sym) [1] [1] E F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2749_24 : ~halts (TM_from_str "1RB1LE_1RC1RF_1LD0RG_1LE0LD_1LF1LD_1LA0RB_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1LF_1RD0LG_1RE0RD_1RF1RD_1RA0LB_0RA---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
