(* BEC7_3007.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 3007) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_3007_00 : ~halts (TM_from_str "1RB1RF_1LC---_0RD1LD_0LE0LE_1LF1LC_1RG0LC_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_0LD1RD_0RE0RE_1RF1RC_1LG0RC_0LA0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G C [1] [1] [0;1;1] [0;1;0] [1;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_3007_01 : ~halts (TM_from_str "1RB1RF_1LC---_0RD1LD_0LE0RC_1LF1LC_1RG0LC_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_0LD1RD_0RE0LC_1RF1RC_1LG0RC_0LA0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G C [1] [1] [0;1;1] [0;1;0] [1;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_3007_02 : ~halts (TM_from_str "1RB1RF_1LC---_0RD1LD_1RC0LE_1LF1LC_1RG0LC_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_0LD1RD_1LC0RE_1RF1RC_1LG0RC_0LA0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G C [1] [1] [0;1;1] [0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1] [0;1;0] [1;0;1] (@nil Sym) [1] [1] G C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_3007_03 : ~halts (TM_from_str "1RB1RF_1LC---_0RE1LD_1LE0LD_0RA1RG_1RC1RE_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_0LE1RD_1RE0RD_0LA1LG_1LC1LE_1LB1RF")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] G D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_3007_04 : ~halts (TM_from_str "1RB1RF_1LC---_1LD1RD_0RA0LE_0RG1LC_1RG1RE_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1RD1LD_0LA0RE_0LG1RC_1LG1LE_1LD0LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G C [1] [1] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1] [1] G C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_3007_05 : ~halts (TM_from_str "1RB1RF_1LC---_1LF1LD_0LE0LC_1LF1LC_1RG0LC_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1RF1RD_0RE0RC_1RF1RC_1LG0RC_0LA0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G C [1] [1] [0;1;1] [0;1;0] [1;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_3007_06 : ~halts (TM_from_str "1RB1RF_1LC---_1LF1LD_0LE0LE_1LF1LC_1RG0LC_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1RF1RD_0RE0RE_1RF1RC_1LG0RC_0LA0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G C [1] [1] [0;1;1] [0;1;0] [1;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_3007_07 : ~halts (TM_from_str "1RB1RF_1LC---_1LF1LD_0LE0RC_1LF1LC_1RG0LC_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1RF1RD_0RE0LC_1RF1RC_1LG0RC_0LA0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G C [1] [1] [0;1;1] [0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1] [0;1;0] [1;0;1] (@nil Sym) [1] [1] G C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_3007_08 : ~halts (TM_from_str "1RB1RF_1LC---_1LF1LD_0RD1LE_0LC0LC_1RG0LD_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1RF1RD_0LD1RE_0RC0RC_1LG0RD_0LA0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G D [1] [1] [0;1;1] [0;1;0] [1;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_3007_09 : ~halts (TM_from_str "1RB1RF_1LC---_1LF1LD_0RD1LE_0LC0LD_1RG0LD_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1RF1RD_0LD1RE_0RC0RD_1LG0RD_0LA0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G D [1] [1] [0;1;1] [0;1;0] [1;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_3007_10 : ~halts (TM_from_str "1RB1RF_1LC---_1LF1LD_0RD1LE_0LC0RC_1RG0LD_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1RF1RD_0LD1RE_0RC0LC_1LG0RD_0LA0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G D [1] [1] [0;1;1] [0;1;0] [1;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_3007_11 : ~halts (TM_from_str "1RB1RF_1LC---_1LF1LD_0RD1LE_0LC0RD_1RG0LD_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1RF1RD_0LD1RE_0RC0LD_1LG0RD_0LA0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G D [1] [1] [0;1;1] [0;1;0] [1;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_3007_12 : ~halts (TM_from_str "1RB1RF_1LC---_1LF1LD_0RD1LE_1RD0LC_1RG0LD_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1RF1RD_0LD1RE_1LD0RC_1LG0RD_0LA0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G D [1] [1] [0;1;1] [0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1] [0;1;0] [1;0;1] (@nil Sym) [1] [1] G D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=010 *)
Lemma bec7_3007_13 : ~halts (TM_from_str "1RB1RF_1LC---_1LF1LD_1RC0LE_1LF1LC_1RG0LC_0RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1RF1RD_1LC0RE_1RF1RC_1LG0RC_0LA0LG")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat G C [1] [1] [0;1;1] [0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1] [0;1;0] [1;0;1] (@nil Sym) [1] [1] G C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0100 *)
Lemma bec7_3007_14 : ~halts (TM_from_str "1RB1RF_1LC---_1LG0LD_1LE0LF_1LF0LC_1RG1LG_1LD0RA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E F [1] [1] [0;0;0;0] [0;1;0;0] [1;1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3007_15 : ~halts (TM_from_str "1RB1RF_1LC---_1RD0LC_0RE0LA_1LB1RA_1RD0RG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1LD0RC_0LE0RA_1RB1LA_1LD0LG_---0LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=1 d1=0110 *)
Lemma bec7_3007_16 : ~halts (TM_from_str "1RB1RF_1LC---_1RD0LC_1LE1RA_0RF1LD_1RC0RG_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC---_1LD0RC_1RE1LA_0LF1RD_1LC0LG_1RB1RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 6%nat C C [1] [0] [0;0;0;0] [0;1;1;0] [1;1;1;1] [0;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3007_18 : ~halts (TM_from_str "1RB1RF_1LC0LA_1LE0RD_0LG1LB_1RA0LD_1LE0RF_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_3007_19 : ~halts (TM_from_str "1RB1RF_1LC0LA_1RD0LC_0RE0LE_1LB1RA_1RD0RG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RA_1LD0RC_0LE0RE_1RB1LA_1LD0LG_---0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3007_20 : ~halts (TM_from_str "1RB1RF_1LC0LA_1RE0LD_1LB0LD_1RB0RA_0RG---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RA_1LE0RD_1RB0RD_1LB0LA_0LG---_0RC0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3007_21 : ~halts (TM_from_str "1RB1RF_1LC0LA_1RE0LD_1LB1RG_1RB0RA_0RG---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RA_1LE0RD_1RB1LG_1LB0LA_0LG---_0RC0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=01000 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_3007_23 : ~halts (TM_from_str "1RB1RF_1LC0LB_1LF0RD_0LG0RE_1RC---_0RG0LB_1RE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RB_1RF0LD_0RG0LE_1LC---_0LG0RB_1LE1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=01000 *)
Lemma bec7_3007_24 : ~halts (TM_from_str "1RB1RF_1LC0LE_0RD0LB_1RA0LD_1LB1RF_1RG---_0RC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0RE_0LD0RB_1LA0RD_1RB1LF_1LG---_0LC0RC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A E [1] [0] [0;1;0;1;0] [0;1;0;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;0;1;0] [0;1;0;0;0] [0;0;1;1;1] [0;1] [1] [0] A E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
