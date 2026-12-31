(* BEC7_2709.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2709) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=5 qL=1 d1=010 *)
Lemma bec7_2709_00 : ~halts (TM_from_str "1RB1LD_1RC0RB_0RD1RF_1LE1LF_1LA0LG_0LB0LC_0LE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat E B [1] [0] [0;0;0] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;0] [1;1;1] [0;1] [1] [0] E B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2709_01 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_---1RF_0RG---_0RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_---1LF_0LG---_0LB1LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2709_02 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_0LA0RF_0RE0RG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_0RA0LF_0LE0LG_1RE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [0] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;0] [1;1] [0] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2709_03 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_0RB1RF_0RE1RG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_0LB1LF_0LE1LG_0LE---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2709_04 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_0RG1RF_0LC---_1LC0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_0LG1LF_0RC---_1RC0RC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2709_05 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_1RF0RE_1RG0LD_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_1LF0LE_1LG0RD_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2709_06 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_1RF0RE_1RG0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_1LF0LE_1LG0LA_1LB---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2709_07 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_1RG0RF_1RG---_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_1LG0LF_1LG---_1LA0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2709_08 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_1RG1RF_0LC---_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_1LG1LF_0RC---_1RD0RD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B D [0] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [0;0] [1;1] [0] [0] B D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2709_09 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LA0RE_0LD1LA_1RG1RF_0LC---_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1LC0LB_1RA0LE_0RD1RA_1LG1LF_0RC---_1LA0LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat B D [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2709_10 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LC0LA_0RE1LE_---1RF_1RB1LG_1LF0LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=5 qL=1 d1=010 *)
Lemma bec7_2709_11 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LC1RA_1LE0RE_1LA0LF_1LE0LG_---1LA") c0.
Proof. solve_becpos7_vm 5000%N 5%nat E B [1] [0] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=10 *)
Lemma bec7_2709_12 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD0RG_1LA0LE_0LF1RD_0LA---_0LD0RA") c0.
Proof. solve_becpos7_vm 5000%N 6%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=10 *)
Lemma bec7_2709_13 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD0RG_1LA0LE_0LF1RD_0LA---_0LD0RE") c0.
Proof. solve_becpos7_vm 5000%N 6%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=6 qL=1 d1=10 *)
Lemma bec7_2709_14 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD0RG_1LA0LE_0LF1RD_0LA---_0LD1LA") c0.
Proof. solve_becpos7_vm 5000%N 6%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=7 qL=1 d1=001 *)
Lemma bec7_2709_15 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD1RA_1LE0RE_1LA0LF_1LG---_0LA0LC") c0.
Proof. solve_becpos7_vm 5000%N 7%nat D B [1] [0] [0;0;0] [0;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=7 qL=1 d1=001 *)
Lemma bec7_2709_16 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD1RA_1LE1RE_1LA0LF_---1LG_0LA0LC") c0.
Proof. solve_becpos7_vm 5000%N 7%nat D B [1] [0] [0;0;0] [0;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=7 qL=1 d1=001 *)
Lemma bec7_2709_17 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD1RA_1LG0RE_1LF0LE_0LA0LC_1LA---") c0.
Proof. solve_becpos7_vm 5000%N 7%nat D B [1] [0] [0;0;0] [0;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2709_18 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD1RB_0RE0LE_1LA1LF_1LA0LG_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2709_19 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD1RB_1LA0LE_1LA1LF_0LB0LG_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2709_20 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD1RB_1LA0LE_1LA1LF_0RA0LG_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2709_21 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD1RB_1LA0LE_1LA1LF_1LA0LG_0LA---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] A B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2709_22 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD1RB_1LA0LE_1LA1LF_1LA0LG_0LE---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2709_23 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD1RB_1LA0LE_1LA1LF_1LB0LG_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2709_24 : ~halts (TM_from_str "1RB1LD_1RC0RB_1LD1RB_1LA0LE_1LA1LF_1LD0LG_0LA---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.
