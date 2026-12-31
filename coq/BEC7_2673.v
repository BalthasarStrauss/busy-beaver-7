(* BEC7_2673.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2673) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2673_00 : ~halts (TM_from_str "1RB1LC_0RC---_1LD1RC_1LE0LA_1RF0LB_0RG0RF_1LG0LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat E F [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] E F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=101 *)
Lemma bec7_2673_01 : ~halts (TM_from_str "1RB1LC_0RC0LC_1RD0LG_1RE0RB_1RF---_0LG1RB_0LA1LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C B [1] [0] [1;0;0] [1;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;0;0] [1;0;1] [0;0;1] (@nil Sym) [1] [0] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2673_02 : ~halts (TM_from_str "1RB1LC_0RC0LE_0RD1RG_1LE1RA_1LE0LF_1LC0LF_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RE_0LD1LG_1RE1LA_1RE0RF_1RC0RF_---1LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2673_03 : ~halts (TM_from_str "1RB1LC_0RC0LF_0RD1RG_1LE1RA_1LE0LF_1LC0LF_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0RF_0LD1LG_1RE1LA_1RE0RF_1RC0RF_---1LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2673_04 : ~halts (TM_from_str "1RB1LC_0RC0RB_0LD1LF_0LE---_0LG1RF_1LE1LA_1RA0LB") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E B [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2673_05 : ~halts (TM_from_str "1RB1LC_0RC0RB_0LD1LF_0LE---_0LG1RF_1LE1LA_1RA0LG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E B [1] [0] [0;0;0] [1;1;0] [1;1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=110 *)
Lemma bec7_2673_06 : ~halts (TM_from_str "1RB1LC_0RC0RB_0LD1LF_0LE---_0LG1RF_1LE1LA_1RA0RD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat E B [1] [0] [0;0;0] [1;1;0] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;0] [1;1;1] [1;1] [1] [0] E B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=1010 *)
Lemma bec7_2673_07 : ~halts (TM_from_str "1RB1LC_0RC0RB_0LD1RB_1LE0LB_1LG1LF_1LE---_0LA1LG") c0.
Proof. solve_becpos7_vm 5000%N 6%nat E B [1] [0] [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=1010 *)
Lemma bec7_2673_08 : ~halts (TM_from_str "1RB1LC_0RC0RB_0LD1RB_1LE0LB_1RG1LF_1LE---_0LA1LG") c0.
Proof. solve_becpos7_vm 5000%N 6%nat E B [1] [0] [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=1010 *)
Lemma bec7_2673_09 : ~halts (TM_from_str "1RB1LC_0RC0RB_0LD1RB_1LE0LD_1LG1LF_1LE---_0LA1LG") c0.
Proof. solve_becpos7_vm 5000%N 6%nat E B [1] [0] [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=1010 *)
Lemma bec7_2673_10 : ~halts (TM_from_str "1RB1LC_0RC0RB_0LD1RB_1LE0LD_1RG1LF_1LE---_0LA1LG") c0.
Proof. solve_becpos7_vm 5000%N 6%nat E B [1] [0] [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=1010 *)
Lemma bec7_2673_11 : ~halts (TM_from_str "1RB1LC_0RC0RB_0LD1RB_1LE0LG_1LF1LD_0LA1LF_0RC---") c0.
Proof. solve_becpos7_vm 5000%N 6%nat E B [1] [0] [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=1010 *)
Lemma bec7_2673_12 : ~halts (TM_from_str "1RB1LC_0RC0RB_0LD1RB_1LE0LG_1LF1LD_0LA1LF_1LE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat E B [1] [0] [0;0;0;0] [1;0;1;0] [1;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [1] [0] E B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=1010 *)
Lemma bec7_2673_13 : ~halts (TM_from_str "1RB1LC_0RC0RB_0LD1RB_1LE0LG_1RF1LD_0LA1LF_0RC---") c0.
Proof. solve_becpos7_vm 5000%N 6%nat E B [1] [0] [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=1010 *)
Lemma bec7_2673_14 : ~halts (TM_from_str "1RB1LC_0RC0RB_0LD1RB_1LE0LG_1RF1LD_0LA1LF_1LE---") c0.
Proof. solve_becpos7_vm 5000%N 6%nat E B [1] [0] [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=1010 *)
Lemma bec7_2673_15 : ~halts (TM_from_str "1RB1LC_0RC0RB_0LD1RB_1LE0RG_1LF1LD_0LA1LF_0LC---") c0.
Proof. solve_becpos7_vm 5000%N 6%nat E B [1] [0] [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2673_16 : ~halts (TM_from_str "1RB1LC_0RC0RB_0RD1RC_1LE1RA_1LF---_0LD0LG_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LB_0LD1LC_1RE1LA_1RF---_0RD0RG_1RC0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat C G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=1 d1=10 *)
Lemma bec7_2673_17 : ~halts (TM_from_str "1RB1LC_0RC0RD_0RD0RF_1LE1RD_1RA0LG_---1LG_0LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_0LC0LD_0LD0LF_1RE1LD_1LA0RG_---1RG_0RE1LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat D G [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;1] [1] [1] [0] D G); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2673_18 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LC_0LE0RF_0LA0LE_0RG0RF_1RD---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C F [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2673_19 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LC_1RE0RB_1LF1RB_1LG0LF_---0LC") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C B [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2673_20 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LC_1RE0RB_1LF1RB_1LG0LF_---1RA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C B [1] [0] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2673_21 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0LC_1RE1LF_1LF1RB_0RB0LG_1LD---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2673_22 : ~halts (TM_from_str "1RB1LC_0RC0RE_1RD0LC_1LA0RD_0LF0RC_1LG0LC_---1LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2673_23 : ~halts (TM_from_str "1RB1LC_0RC0RE_1RD0LC_1LA0RD_0LF0RC_1LG1RA_---0LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2673_24 : ~halts (TM_from_str "1RB1LC_0RC0RE_1RD0LC_1LA0RD_0LF0RF_1LG0LC_---1LE") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C D [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
