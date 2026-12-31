(* BEC7_2708.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2708) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=01 *)
Lemma bec7_2708_00 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LA0RF_0LG1LE_0LA---_0RC0LG_1LB0LG") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat G C [0] [0] [0;0] [0;1] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [0;1] [1;0] [0;1] [0] [0] G C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=001 *)
Lemma bec7_2708_01 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA0RG_0RE0LC_1RF1LE_1LD1RD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA0LG_0LE0RC_1LF1RE_1RD1LD_0RF---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 2%nat D D [1] [1] [1;0;1] [0;0;1] [1;0;1] (@nil Sym) 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=1110 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2708_03 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0LF_1LA1LE_0RC1LG_1LA1RE_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2708_04 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RA_1LF0LE_1RA1LE_0LG0LC_---0LA") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2708_05 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RA_1LF0LE_1RA1LE_0LG0LC_---0RB") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2708_06 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RA_1LF0LE_1RA1LE_0LG0LC_---1LE") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2708_07 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RA_1LF0LE_1RA1LE_0LG0LC_---1RE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] E B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2708_08 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RA_1LF0LE_1RA1LE_1LG0LC_---0RF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2708_09 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RA_1LF0LE_1RA1LE_1LG0LC_---1RD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2708_10 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RC_1LF1LE_0LF1LG_1LC0LA_1RB---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D C [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] D C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2708_11 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RF_1LA1LE_0RF1LF_0LA0LG_1LA---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2708_12 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA0RF_1LA1LE_0RF1LG_0LA0LD_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2708_13 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA1RB_1LA0LE_0LF1LG_0RB---_1LC1RD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] A B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2708_14 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA1RB_1LA0LE_1LD0LF_0RA1LG_1LC---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2708_15 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA1RB_1LA0LE_1LF1LG_0RA---_1LC1RD") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2708_16 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA1RB_1LA0LE_1LF1LG_1LA---_1LC1RD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] A B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2708_17 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA1RB_1LA0LE_1RC0LF_0RA1LG_1LC---") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2708_18 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LA1RE_1LA0LA_0RF0RG_0LA1RF_---0RC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2708_19 : ~halts (TM_from_str "1RB1LD_1RC0RB_0LD1LE_1LA1LE_0LA1LF_0LG0LC_0RA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] A B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=010 *)
Lemma bec7_2708_20 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD0RF_1LE0RF_1LA0LF_0RG0LE_0LB---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E B [1] [0] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=010 *)
Lemma bec7_2708_21 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD0RG_1LE0RF_1LA0LG_---0LE_1RC0LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat E B [1] [0] [0;0;0] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;0] [1;1;1] [0;1] [1] [0] E B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=010 *)
Lemma bec7_2708_22 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD0RG_1LE1LF_1LA0LG_0RC---_1RC0LE") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E B [1] [0] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=010 *)
Lemma bec7_2708_23 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD0RG_1LE1RF_1LA0LG_---1LC_1RC0LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat E B [1] [0] [0;0;0] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;0] [1;1;1] [0;1] [1] [0] E B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=010 *)
Lemma bec7_2708_24 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD1RF_1LE1LF_1LA0LG_0LB0LB_0LE---") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E B [1] [0] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.
