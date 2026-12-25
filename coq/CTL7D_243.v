(* CTL7D_243.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 243) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_243_00 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LA0LD_0LE---_1LF0LA_0LG1RE_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_0RA0RD_0RE---_1RF0RA_0RG1LE_0LA1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_243_01 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LA0LD_0LE---_1LF0LA_1RB1RE_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_0RA0RD_0RE---_1RF0RA_1LB1LE_0LA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_243_02 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LA0LD_0LE---_1LF0LA_1RB1RE_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_0RA0RD_0RE---_1RF0RA_1LB1LE_0LA1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_243_03 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LA0LD_0LE---_1LF0LA_1RB1RE_0RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_0RA0RD_0RE---_1RF0RA_1LB1LE_0LF0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_243_04 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LA0LD_0LE---_1LF0LA_1RB1RE_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_0RA0RD_0RE---_1RF0RA_1LB1LE_0LF1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_243_05 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LA0RD_1RF1RE_1LA1RD_0RA0RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_0RA0LD_1LF1LE_1RA1LD_0LA0LD_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_243_06 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LF0LD_0LE---_1LF0LA_1RB1RE_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_0RF0RD_0RE---_1RF0RA_1LB1LE_0LA1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_243_07 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LF0LD_0LE---_1LF0LA_1RB1RE_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_0RF0RD_0RE---_1RF0RA_1LB1LE_0LA1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_243_08 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LF0LD_0LE---_1LF0LA_1RB1RE_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_0RF0RD_0RE---_1RF0RA_1LB1LE_0LF1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_243_09 : ~halts (TM_from_str "1RB0LB_1LC0RG_0LF1RD_---1RE_0RB1RC_0RA1LG_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_0RF1LD_---1LE_0LB1LC_0LA1RG_0LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_243_10 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LD0LB_1RE0LA_0RF1RE_---1RB_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_1RD0RB_1LE0RA_0LF1LE_---1LB_1RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_243_11 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LD0LB_1RE0LA_1RF1RE_---0LG_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_1RD0RB_1LE0RA_1LF1LE_---0RG_1RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_243_12 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LD1LB_0LE0LF_1RF1LB_0LB---_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_1RD1RB_0RE0RF_1LF1RB_0RB---_1LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_243_13 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LE1RD_0RA1LD_0RF0LC_---1RE_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_1RE1LD_0LA1RD_0LF0RC_---1LE_1LA1LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_243_14 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RE0LD_0LB1LE_1RF0LD_0RA0RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_1LE0RD_0RB1RE_1LF0RD_0LA0LC_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_243_15 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RE0LD_0LC1LF_1RC1RA_0LD1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_1LE0RD_0RC1RF_1LC1LA_0RD1RE_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_243_16 : ~halts (TM_from_str "1RB0LB_1LC1LA_0LA0LD_1RE1LD_0RC1RF_---0RG_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_0RA0RD_1LE1RD_0LC1LF_---0LG_0LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_243_17 : ~halts (TM_from_str "1RB0LB_1LC1LA_0LD0RA_1RE0LA_0RF---_1RG1RE_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_0RD0LA_1LE0RA_0LF---_1LG1LE_0LB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_243_18 : ~halts (TM_from_str "1RB0LB_1LC1LA_0RD1LA_---0RE_1RD1LF_1RG0RG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_0LD1RA_---0LE_1LD1RF_1LG0LG_1LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_243_19 : ~halts (TM_from_str "1RB0LB_1LC1LA_1RE0LD_0RA1LB_1LE1RF_0RG1RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_1LE0RD_0LA1RB_1RE1LF_0LG1LA_---1LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_243_20 : ~halts (TM_from_str "1RB0LB_1LC1LA_1RE0LD_0RA1LB_1RA1RF_0RG1RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_1LE0RD_0LA1RB_1LA1LF_0LG1LA_---1LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_243_21 : ~halts (TM_from_str "1RB0LB_1LC1LA_1RE0LD_0RE1LB_1RA1RF_0RG1RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_1LE0RD_0LE1RB_1LA1LF_0LG1LA_---1LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_243_22 : ~halts (TM_from_str "1RB0LB_1LC1LA_1RE0LD_1LC1LB_1LE1RF_0RG1RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_1LE0RD_1RC1RB_1RE1LF_0LG1LA_---1LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_243_23 : ~halts (TM_from_str "1RB0LB_1LC1LA_1RE0LD_1LC1LB_1RA1RF_0RG1RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_1LE0RD_1RC1RB_1LA1LF_0LG1LA_---1LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_243_24 : ~halts (TM_from_str "1RB0LB_1LC1LA_1RE0LD_1RE1LB_1LE1RF_0RG1RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_1LE0RD_1LE1RB_1RE1LF_0LG1LA_---1LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
