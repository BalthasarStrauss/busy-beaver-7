(* BEC7_2900.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2900) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10110 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2900_01 : ~halts (TM_from_str "1RB1LG_0LC---_0LG1RD_1RE0LA_1RF0RE_0LA1RA_1LC1LF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2900_02 : ~halts (TM_from_str "1RB1LG_0LC---_0LG1RD_1RE0LG_1RF0RE_0LA1RA_1LC1LF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] F E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2900_03 : ~halts (TM_from_str "1RB1LG_0LC---_0LG1RD_1RE0RB_1RF0RE_0LA1RA_1LC1LF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat F E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2900_04 : ~halts (TM_from_str "1RB1LG_0LC---_1LD0RC_0LE0RA_1RF1LA_1RC0LC_1LD0LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2900_05 : ~halts (TM_from_str "1RB1LG_0LC---_1LD0RC_0LE1LD_1RF1LA_1RC0LC_0LA0LF") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D C [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=0 d1=11 *)
Lemma bec7_2900_06 : ~halts (TM_from_str "1RB1LG_0LC---_1RD0LC_0RE0RA_1LF1RF_1LC1RG_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_1LD0RC_0LE0LA_1RF1LF_1RC1LG_1LD0LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A C [0] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2900_07 : ~halts (TM_from_str "1RB1LG_0LC---_1RD0LD_1LE0RD_0LF0RA_1RC1LA_1LE0LC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2900_08 : ~halts (TM_from_str "1RB1LG_0LC---_1RD0LD_1LE0RD_0LF1LE_1RC1LA_0RG0LC") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat E D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] E D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=11 *)
Lemma bec7_2900_09 : ~halts (TM_from_str "1RB1LG_0LC0LF_1LB1LD_1RE---_0RC0RE_0LG1LG_0LD1LA") c0.
Proof. solve_becpos7_vm 5000%N 2%nat G E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2900_10 : ~halts (TM_from_str "1RB1LG_0LC0RA_0LG1LD_1LE---_0RF0LC_1LA0RF_1RF0LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2900_11 : ~halts (TM_from_str "1RB1LG_0LC0RA_1LD1LC_0RE1LF_1LA0RE_1RG---_1RE0LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=6 qL=1 d1=0101 *)
Lemma bec7_2900_12 : ~halts (TM_from_str "1RB1LG_0LC0RA_1LE1LD_1LC0LF_1RD0LE_0LD1LA_0RB---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 6%nat D A [1] [0] [0;0;0;0] [0;1;0;1] [0;1;0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;0;1] [1;1;1;1] [0;1;0;1] [1] [0] D A); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2900_13 : ~halts (TM_from_str "1RB1LG_0LC0RA_1RG1LD_1LE---_0RF1LC_1LA0RF_1RF0LG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat G F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2900_14 : ~halts (TM_from_str "1RB1LG_0LC0RB_0RA1LD_1LE---_0LF1LC_0LG0LF_1LA1LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] A B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2900_15 : ~halts (TM_from_str "1RB1LG_0LC0RB_0RA1LD_1LE0LF_0LF0LA_1LA0LA_1LA---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2900_16 : ~halts (TM_from_str "1RB1LG_0LC0RB_0RA1LD_1LE0LG_0LF0LA_1LB0LA_1LA---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2900_17 : ~halts (TM_from_str "1RB1LG_0LC0RB_0RD0LD_1LE---_0LF0RA_1RA1LA_1LE0LC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat E B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2900_18 : ~halts (TM_from_str "1RB1LG_0LC0RB_0RD1LC_0LE1LD_1RF0LA_1RB1LC_1LE---") c0.
Proof. solve_becpos7_vm 5000%N 3%nat C B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2900_19 : ~halts (TM_from_str "1RB1LG_0LC0RB_0RD1LC_0LE1LD_1RF0LA_1RB1RC_1LE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2900_20 : ~halts (TM_from_str "1RB1LG_0LC0RB_0RD1LD_0LE1LA_1LF---_1RG0LD_1RC1RF") c0.
Proof. solve_becpos7_vm 5000%N 2%nat A B [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2900_21 : ~halts (TM_from_str "1RB1LG_0LC0RB_0RD1LD_0LE1LD_1RA0LF_---1LG_1LA1RE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] A B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2900_22 : ~halts (TM_from_str "1RB1LG_0LC0RB_0RD1LD_0LE1RF_1RA0LA_---1LC_1LE1RD") c0.
Proof. solve_becpos7_vm 5000%N 3%nat D B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2900_23 : ~halts (TM_from_str "1RB1LG_0LC0RB_0RD1LD_0LE1RF_1RF0LA_1RB1LC_1LE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D B [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] D B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2900_24 : ~halts (TM_from_str "1RB1LG_0LC0RB_0RE1LD_1LA1LE_0LF---_1RA0LC_1LA1RF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat A B [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] A B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
