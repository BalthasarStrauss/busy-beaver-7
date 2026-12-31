(* BEC7_2886.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2886) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=1 qL=0 d1=10 *)
Lemma bec7_2886_00 : ~halts (TM_from_str "1RB1LF_1LB1RC_---0RD_1LE0RF_1RA0LG_1LG1RF_0LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RB1LC_---0LD_1RE0LF_1LA0RG_1RG1LF_0RE1LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 1%nat F E [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;0] [1] [0] [0] F E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0001 *)
Lemma bec7_2886_01 : ~halts (TM_from_str "1RB1LF_1LC---_0LD1RD_0RA1RE_0LA0RE_1LG0LC_1LE0LD") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F E [1] [0] [0;0;1;1] [0;0;0;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;1;1] [0;0;0;1] [0;1;1;1] (@nil Sym) [1] [0] F E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=1010 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=0 d1=11 *)
Lemma bec7_2886_03 : ~halts (TM_from_str "1RB1LF_1LC---_1LD1LB_0RE0RA_0RE1RD_1LG0LF_1RE0LF") c0.
Proof. solve_becpos7_vm 5000%N 2%nat F E [0] [0] [0;0] [1;1] [0;0] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2886_04 : ~halts (TM_from_str "1RB1LF_1LC---_1RD0LC_1LE0RD_0LF1LC_1RG0LE_0RA0RF") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 2%nat C D [1] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [1;1] [1] [1] [0] C D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2886_05 : ~halts (TM_from_str "1RB1LF_1LC---_1RD1LB_0LE0RE_0LA1RF_1LG1LD_0LA1RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B F [1] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=01 *)
Lemma bec7_2886_06 : ~halts (TM_from_str "1RB1LF_1LC---_1RD1LB_0LG0RE_---1RF_1LG1LD_0LA1RG") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B F [1] [1] [0;0] [0;1] [1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=1001 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=4 qL=1 d1=10 *)
Lemma bec7_2886_08 : ~halts (TM_from_str "1RB1LF_1LC0LA_1LA1LD_1RE0LA_0RB0RE_1LG---_0LD0LC") c0.
Proof. solve_becpos7_vm 5000%N 4%nat D E [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2886_09 : ~halts (TM_from_str "1RB1LF_1LC0LC_0RD0LB_0RG1RE_1RF---_0LA0RB_1LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RC_0LD0RB_0LG1LE_1LF---_0RA0LB_1RF1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat G B [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2886_10 : ~halts (TM_from_str "1RB1LF_1LC0LC_0RG1RD_1RB1RE_1LA0RC_1RE0LF_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RC_0LG1LD_1LB1LE_1RA0LC_1LE0RF_1LD---")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=010 *)
Lemma bec7_2886_11 : ~halts (TM_from_str "1RB1LF_1LC0LC_1RD1LD_1LB0RE_1LF1RC_0LG---_0LC0LA") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat B C [1] [1] [0;0;0] [0;1;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [0;1;0] [1;1;1] [0;1] [1] [1] B C); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=010 *)
Lemma bec7_2886_12 : ~halts (TM_from_str "1RB1LF_1LC0LC_1RD1LD_1LB0RE_1LF1RC_0LG---_0RB0LA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B C [1] [1] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=010 *)
Lemma bec7_2886_13 : ~halts (TM_from_str "1RB1LF_1LC0LC_1RD1LD_1LB0RE_1LF1RC_0LG---_1RD0LA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B C [1] [1] [0;0;0] [0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2886_14 : ~halts (TM_from_str "1RB1LF_1LC0LC_1RG1RD_1RB1RE_1LA0RC_1RE0LF_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RC_1LG1LD_1LB1LE_1RA0LC_1LE0RF_1RE---")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B F [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=2 qL=1 d1=10 *)
Lemma bec7_2886_15 : ~halts (TM_from_str "1RB1LF_1LC0LD_1LD0LB_1RE0LG_1RF0RF_0LA0RE_0RB---") c0.
Proof. solve_becpos7_vm 5000%N 2%nat D F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2886_16 : ~halts (TM_from_str "1RB1LF_1LC0LE_---1LD_1LE0LD_0RF0RA_0LB1RG_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RE_---1RD_1RE0RD_0LF0LA_0RB1LG_0RE1LA")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat A D [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2886_17 : ~halts (TM_from_str "1RB1LF_1LC0LE_1LE0LD_0LB---_0RA1LG_1RG1RE_1LB0RF") c0.
Proof. solve_becpos7_vm 5000%N 3%nat B E [1] [1] [0;0;0;0] [0;0;1;0] [1;1;1;1] [0;0;1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2886_18 : ~halts (TM_from_str "1RB1LF_1LC0LF_---1LD_1LE0LD_0RF0LB_1RG0RA_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0RF_---1RD_1RE0RD_0LF0RB_1LG0LA_---1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat A D [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=0100 *)
Lemma bec7_2886_20 : ~halts (TM_from_str "1RB1LF_1LC0RA_0LA0LD_1LE0RE_1RC1LC_1RB0LG_0LE---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat D B [0] [1] [0;1;1;1] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;1] [0;1;0;0] [1;1;1;0] [0;1] [0] [1] D B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2886_22 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RC0LD_0LE0LA_1RF1LC_0RF1RG_1RB---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E F [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;0] [1] [0] [0] E F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2886_23 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RC0LD_0LE0LA_1RF1LC_0RG---_0RG1RA") c0.
Proof. solve_becpos7_vm 5000%N 3%nat E G [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2886_24 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RC0LD_0LE1LB_1RF1LC_0RF1RG_1RB---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat E F [0] [0] [0;0] [1;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;0] [0;0] [1] [0] [0] E F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.
