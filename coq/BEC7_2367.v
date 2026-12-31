(* BEC7_2367.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2367) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2367_00 : ~halts (TM_from_str "1RB0LC_1RC0LA_1RD0RF_0RE0LG_1LF1RG_1LA0RA_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RA_1LD0LF_0LE0RG_1RF1LG_1RA0LA_---1LC")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat D C [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=7 qL=1 d1=1010 *)
Lemma bec7_2367_01 : ~halts (TM_from_str "1RB0LC_1RC0LB_0RD0LF_1RE1RG_1LC1RF_1LB1RA_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RB_0LD0RF_1LE1LG_1RC1LF_1RB1LA_0LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 7%nat C B [1] [0] [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=1000 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=1000 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2367_04 : ~halts (TM_from_str "1RB0LC_1RC0LC_1LA1LD_0LE0RC_1RF0LD_0RF1RG_0RB---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E F [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=1111 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=1111 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2367_07 : ~halts (TM_from_str "1RB0LC_1RC0LD_1LA1LC_0RG0RE_1RF---_0LB1RD_1RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RD_1RA1RC_0LG0LE_1LF---_0RB1LD_1LG0LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B A [0] [1] [0;1] [1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1] [1;1] [1;0] (@nil Sym) [0] [1] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2367_08 : ~halts (TM_from_str "1RB0LC_1RC0LD_1LA1LC_0RG0RE_1RF---_1RG1RD_1RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RD_1RA1RC_0LG0LE_1LF---_1LG1LD_1LG0LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B A [0] [1] [0;1] [1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1] [1;1] [1;0] (@nil Sym) [0] [1] B A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2367_09 : ~halts (TM_from_str "1RB0LC_1RC0LD_1RD1LE_0LA0RD_---1LF_1LG0RB_1LA0RE") c0.
Proof. solve_becpos7_vm 5000%N 5%nat G D [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2367_10 : ~halts (TM_from_str "1RB0LC_1RC0LD_1RD1LE_0LA0RD_---1LF_1LG0RB_1LA1LG") c0.
Proof. solve_becpos7_vm 5000%N 5%nat G D [1] [0] [0;0;0] [1;1;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2367_11 : ~halts (TM_from_str "1RB0LC_1RC0LD_1RD1LE_0LA0RD_---1LF_1RG0RB_1LA1LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat G D [1] [0] [0;0;0] [1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;1] [1;1;1] [1;1;1] [1] [0] G D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=6 qL=1 d1=0110 *)
Lemma bec7_2367_12 : ~halts (TM_from_str "1RB0LC_1RC0LD_1RD1RF_1LE0RD_0RC1LA_0LA1RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RD_1LD1LF_1RE0LD_0LC1RA_0RA1LG_1LB---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat B C [1] [0] [0;0;0;0] [0;1;1;0] [0;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;1;0] [1;1;1;1] [0;1;1] [1] [0] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2367_13 : ~halts (TM_from_str "1RB0LC_1RC0LE_0LD0RF_0RA1LB_1RF---_1RG0RF_0LA1LG") c0.
Proof. solve_becpos7_vm 5000%N 4%nat G F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2367_14 : ~halts (TM_from_str "1RB0LC_1RC0LE_1RD0RF_1LE0RD_0RA0LB_1RG---_1RE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RE_1LD0LF_1RE0LD_0LA0RB_1LG---_1LE1RD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D B [0] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2367_15 : ~halts (TM_from_str "1RB0LC_1RC0LE_1RD1LG_1LE0RD_0LF1LE_1RB1LA_---1RD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=100 *)
Lemma bec7_2367_16 : ~halts (TM_from_str "1RB0LC_1RC0LF_0LD0RA_0LE1LA_1RF0LC_0RF1LG_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E F [0] [0] [0;0;0] [1;0;0] [0;0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=100 *)
Lemma bec7_2367_17 : ~halts (TM_from_str "1RB0LC_1RC0LF_0LD0RA_0LE1LA_1RF1RG_0RF1LG_0LA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E F [0] [0] [0;0;0] [1;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;0;0] [0;0;0] [1] [0] [0] E F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=100 *)
Lemma bec7_2367_18 : ~halts (TM_from_str "1RB0LC_1RC0RB_0LD0RA_0LB1RE_1LF---_0RA0LG_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LB_0RD0LA_0RB1LE_1RF---_0LA0RG_1RA1RE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat C G [1] [0] [1;1;0] [1;0;0] [1;0;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=1010 *)
Lemma bec7_2367_19 : ~halts (TM_from_str "1RB0LC_1RC0RB_0LD0RB_0LG1LE_1LD0LF_1LE---_1LA1RF") c0.
Proof. solve_becpos7_vm 5000%N 6%nat D B [1] [0] [0;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2367_20 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD0LF_1LE0LA_1LB0LG_---1RD_1RA1LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D B [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] D B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2367_21 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD0RG_1LA1LE_0LF1LD_0LF0RC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LB_1RD0LG_1RA1RE_0RF1RD_0RF0LC_---0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B F [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=0100 *)
Lemma bec7_2367_22 : ~halts (TM_from_str "1RB0LC_1RC0RB_1LD1RG_1LG0LE_1LC0LF_1LB---_1LA0RB") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat G B [1] [0] [1;1;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [1;1;0;0] [0;1;0;0] [1;0;1;1] [0;1] [1] [0] G B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0001 *)
