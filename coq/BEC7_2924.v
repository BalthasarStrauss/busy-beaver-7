(* BEC7_2924.v — 25 machine-checked axiom-free BB(7) BEC7 Binary-Counter proofs (shard 2924) *)
From BusyCoq Require Import BEC7_Base.

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2924_00 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LD1RF_1LE0RE_1RB0LE_---1RG_0LG0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RA_1RD1LF_1RE0LE_1LB0RE_---1LG_0RG0LD")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0] [1;1] [1;1] [1;1] [1] [0] B E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2924_01 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LD1RF_1LE0RE_1RB0LE_---1RG_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RA_1RD1LF_1RE0LE_1LB0RE_---1LG_1RB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2924_02 : ~halts (TM_from_str "1RB1RA_0RC0LA_1LD1RF_1LE0RE_1RB0LE_---1RG_1RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RA_1RD1LF_1RE0LE_1LB0RE_---1LG_1LB0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=0 d1=0100 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=1000 *)
Lemma bec7_2924_04 : ~halts (TM_from_str "1RB1RA_0RC0LA_1RD---_1LE0RA_1LG0LF_0LE1LD_1RG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RA_1LD---_1RE0LA_1RG0RF_0RE1RD_1LG1LB")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat D F [1] [0] [0;0;0;0] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;0;0] [0;1;0;1] [1] [1] [0] D F); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=1 d1=0010 *)
Lemma bec7_2924_05 : ~halts (TM_from_str "1RB1RA_0RC0LD_0LD0LF_1RE0RA_1LC0LG_1LA1LE_---0LE") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C B [1] [1] [0;1;1;0] [0;0;1;0] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1] [1] C B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2924_06 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LD1RD_1LE1RF_1RB0LE_0LA0RG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RD_1RD1LD_1RE1LF_1LB0RE_0RA0LG_---0LE")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=4 qL=1 d1=11 *)
Lemma bec7_2924_07 : ~halts (TM_from_str "1RB1RA_0RC0LF_1LD1RF_1LE0RE_1RB0LE_---1RG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RF_1RD1LF_1RE0LE_1LB0RE_---1LG_0RA0LD")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 4%nat B E [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=11 *)
Lemma bec7_2924_08 : ~halts (TM_from_str "1RB1RA_0RC0LF_1RD0RA_0RE1RD_1LF---_1LG1RB_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RF_1LD0LA_0LE1LD_1RF---_1RG1LB_1RB0RG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat D G [1] [0] [0;0] [1;1] [1;1] [1;1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=5 qL=1 d1=1000 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=0 d1=0100 *)
Lemma bec7_2924_10 : ~halts (TM_from_str "1RB1RA_0RC0LG_1RD---_1LE0RA_0LG0LF_0LE1LD_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RG_1LD---_1RE0LA_0RG0RF_0RE1RD_1LC1LA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat C E [0] [0] [0;0;0;0] [0;1;0;0] [0;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [0;1;0;0] [1;0;1;0] [0;1] [0] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2924_11 : ~halts (TM_from_str "1RB1RA_0RC0LG_1RD0RA_1RE---_1LF1RD_1LB0LF_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0RG_1LD0LA_1LE---_1RF1LD_1RB0RF_1RF1LB")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E F [1] [0] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=10 *)
Lemma bec7_2924_12 : ~halts (TM_from_str "1RB1RA_0RC0RA_0LD0RF_1LE---_0RA1LC_1LG1RF_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LA_0RD0LF_1RE---_0LA1RC_1RG1LF_0RG0LC")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat F G [0] [0] [0;0] [1;0] [0;0] [1] 15000%N. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2924_13 : ~halts (TM_from_str "1RB1RA_0RC0RA_0LD1RG_0LE0LF_0LF1LC_1LA1LD_0RB---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F B [0] [1] [0;1] [1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1] [1;1] [1;0] (@nil Sym) [0] [1] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS_EXP mir=False T0=5000 bsz=3 qL=0 d1=11 *)
Lemma bec7_2924_14 : ~halts (TM_from_str "1RB1RA_0RC0RA_0LD1RG_0LE0LF_1RC1LC_1LA1LD_0RB---") c0.
Proof. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat F B [0] [1] [0;1] [1;1] (@nil Sym))) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;1] [1;1] [1;0] (@nil Sym) [0] [1] F B); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=2 qL=1 d1=110 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)
Lemma bec7_2924_16 : ~halts (TM_from_str "1RB1RA_0RC0RA_1LD---_1RE0LF_1LF1RD_0RG1LE_0RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LA_1RD---_1LE0RF_1RF1LD_0LG1RE_0LB1LG")). check_mirror_id7_bec. solve_becpos7_vm 5000%N 3%nat E E [1] [1] [0;0] [1;0] [1;1] [1] 15000%N. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=10 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=5 qL=1 d1=111 *)
Lemma bec7_2924_18 : ~halts (TM_from_str "1RB1RA_0RC0RB_1LD0RA_1LE0LD_1LF1LD_0RA0LG_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LB_1RD0LA_1RE0RD_1RF1RD_0LA0RG_---1RA")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 5%nat A D [1] [0] [0;0;0] [1;1;1] [1;1;1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0] [1;1;1] [1;1;1] [1;1;1] [1] [0] A D); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=1000 *)

(* BEC7 BEC_POS_EXP mir=True T0=5000 bsz=3 qL=0 d1=1000 *)
Lemma bec7_2924_20 : ~halts (TM_from_str "1RB1RA_0RC0RB_1LD1RF_0LE0RB_1LF0LD_0RA1LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_0LC0LB_1RD1LF_0RE0LB_1RF0RD_0LA1RG_---0RE")). check_mirror_id7_bec. apply bec7_halts_bridge; apply (Inductive72.decide_hlin_nonhalt_spec (Inductive72.config_exploop (Inductive72.config_BEC_Pos 5000%N 3%nat C E [0] [0] [0;0;0;0] [1;0;0;0] [1])) 15000%N); [ unfold Inductive72.Config_WF; cbn; constructor; [| constructor]; eapply (prove_binary_Pos_inc_WF _ [0;0;0;0] [1;0;0;0] [1;0;1;0] [1] [0] [0] C E); intros; unfold s0; simpl_tape; es | vm_cast_no_check (eq_refl true) ]. Qed.

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=0 d1=1000 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=3 qL=1 d1=0100 *)

(* BEC7 BEC_POS mir=False T0=5000 bsz=3 qL=1 d1=0010 *)

(* BEC7 BEC_POS mir=True T0=5000 bsz=6 qL=0 d1=10101 *)
