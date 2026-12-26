(* CTL7D_2089.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2089) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2089_00 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LE0LD_1LC1LC_0RA0LC_1RG---_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RE0RD_1RC1RC_0LA0RC_1LG---_1LE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2089_01 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1LD_0LE1LC_1RF0LD_0RE1RG_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1RD_0RE1RC_1LF0RD_0LE1LG_1RG0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2089_02 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1LE_1LE0LC_1RA0LD_0RG1RE_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1RE_1RE0RC_1LA0RD_0LG1LE_0RG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2089_03 : ~halts (TM_from_str "1RB1RF_1RC0LE_1LD1LC_1RA1RE_1LC1LB_---0RG_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_1RD1RC_1LA1LE_1RC1RB_---0LG_1LD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2089_04 : ~halts (TM_from_str "1RB1RF_1RC0RA_0RD0LD_1LE0LF_1LC---_1RA0LG_0RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_0LD0RD_1RE0RF_1RC---_1LA0RG_0LD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2089_05 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD0LD_0LE1LC_1RA0RC_0RG1LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LE_1RD0RD_0RE1RC_1LA0LC_0LG1RC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2089_06 : ~halts (TM_from_str "1RB1RF_1RC0RG_0LD0LE_1LE0LD_1RA1LF_1LF1LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LG_0RD0RE_1RE0RD_1LA1RF_1RF1RC_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2089_07 : ~halts (TM_from_str "1RB1RF_1RC1LC_0LD1LB_1RE0LC_0RD1RF_0RA1RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RC_0RD1RB_1LE0RC_0LD1LF_0LA1LG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2089_08 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB0RG_1RE0LB_---1RA_1LC0LA_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RD_1RB0LG_1LE0RB_---1LA_1RC0RA_1LE0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2089_09 : ~halts (TM_from_str "1RB1RF_1RC1RA_0RD0LE_1LE1RB_1LC0LE_0LB0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LA_0LD0RE_1RE1LB_1RC0RE_0RB0RG_---1RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2089_10 : ~halts (TM_from_str "1RB1RF_1RC1RB_1LD1LG_1RA0LE_1LD0LE_0RD1RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LB_1RD1RG_1LA0RE_1RD0RE_0LD1LB_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2089_11 : ~halts (TM_from_str "1RB1RG_0LC0LF_0LD1LB_1RE1RD_0RA---_0LG0RD_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RF_0RD1RB_1LE1LD_0LA---_0RG0LD_1LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2089_12 : ~halts (TM_from_str "1RB1RG_0LC0RC_0RE1LD_1LB0LD_1LF---_1RA1LF_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LC_0LE1RD_1RB0RD_1RF---_1LA1RF_1LF0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2089_13 : ~halts (TM_from_str "1RB1RG_0LC1RC_0RG1RD_0RE---_1LE1RF_1RA0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LC_0LG1LD_0LE---_1RE1LF_1LA0RG_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2089_14 : ~halts (TM_from_str "1RB1RG_0LC1RD_1LA1LC_0RG0RE_0RF0LE_0RC---_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LD_1RA1RC_0LG0LE_0LF0RE_0LC---_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2089_15 : ~halts (TM_from_str "1RB1RG_0RC---_1LD0RF_1RE0LF_0RG1RC_0RG0LD_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1RD0LF_1LE0RF_0LG1LC_0LG0RD_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2089_16 : ~halts (TM_from_str "1RB1RG_0RC1LC_1RD1RE_1LB0LD_0RA1RF_0RB1LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RC_1LD1LE_1RB0RD_0LA1LF_0LB1RD_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2089_17 : ~halts (TM_from_str "1RB1RG_0RC1LF_1LD---_1LE0RG_1LF0LE_1LG0LF_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RF_1RD---_1RE0LG_1RF0RE_1RG0RF_1LD1LA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2089_18 : ~halts (TM_from_str "1RB1RG_0RC1RD_1LD---_1LE1RF_1RA1LF_0LB0RG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LD_1RD---_1RE1LF_1LA1RF_0RB0LG_1LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2089_19 : ~halts (TM_from_str "1RB1RG_0RC1RE_1RD0LA_1LD0LE_1LF1RA_0RC0LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LE_1LD0RA_1RD0RE_1RF1LA_0LC0RC_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2089_20 : ~halts (TM_from_str "1RB1RG_1LB1LC_0RD0LF_1RA1RE_1RC1RC_0LC0LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB1RC_0LD0RF_1LA1LE_1LC1LC_0RC0RE_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2089_21 : ~halts (TM_from_str "1RB1RG_1LC---_1LD1LC_0LE0LA_1RF0LC_0RG0RA_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1RD1RC_0RE0RA_1LF0RC_0LG0LA_1RE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2089_22 : ~halts (TM_from_str "1RB1RG_1LC0LA_---0LD_1RE0LE_0RF1LC_1LA1RE_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_---0RD_1LE0RE_0LF1RC_1RA1LE_1RA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2089_23 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RF1LD_0RE1LG_---1LC_1RC0RD_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1LF1RD_0LE1RG_---1RC_1LC0LD_1LA1RB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2089_24 : ~halts (TM_from_str "1RB1RG_1LC0LE_0LD0LC_0RE1LF_1RE0RA_1LA0LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_0RD0RC_0LE1RF_1LE0LA_1RA0RB_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
