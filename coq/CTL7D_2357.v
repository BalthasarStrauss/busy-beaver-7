(* CTL7D_2357.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2357) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2357_00 : ~halts (TM_from_str "1RB0RC_1LC1LA_1LG1RD_0RB1LE_---0LF_1RA0LD_0LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RA_1RG1LD_0LB1RE_---0RF_1LA0RD_0RF0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2357_01 : ~halts (TM_from_str "1RB0RC_1LC1LA_1RD0LB_0RB1RE_0RF1RF_1RA0LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RA_1LD0RB_0LB1LE_0LF1LF_1LA0RG_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2357_02 : ~halts (TM_from_str "1RB0RC_1LC1LE_1RA1LD_0LC0LF_0LG0RD_1RC0LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RE_1LA1RD_0RC0RF_0RG0LD_1LC0RB_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2357_03 : ~halts (TM_from_str "1RB0RC_1LC1RA_1LF0LD_0RD1LE_0LB0LG_0RB0LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1RF0RD_0LD1RE_0RB0RG_0LB0RF_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2357_04 : ~halts (TM_from_str "1RB0RC_1LC1RB_1RA1LD_0RE1LF_---0LB_1LG0LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LB_1LA1RD_0LE1RF_---0RB_1RG0RC_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2357_05 : ~halts (TM_from_str "1RB0RC_1RC1RG_0LD1LC_1RE1LD_1RF0LC_---0RA_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LG_0RD1RC_1LE1RD_1LF0RC_---0LA_0RF1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2357_06 : ~halts (TM_from_str "1RB0RD_0LC0RF_1LA0LD_1LE1LD_1LA1LB_---1RG_1RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LF_1RA0RD_1RE1RD_1RA1RB_---1LG_1LD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2357_07 : ~halts (TM_from_str "1RB0RD_0LC1LC_0LD1LC_1RE0LE_1RF1LG_1LB0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1RC_0RD1RC_1LE0RE_1LF1RG_1RB0RA_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2357_08 : ~halts (TM_from_str "1RB0RD_0RC0RF_1LD1LG_0LE0RE_1RF0LC_0RA---_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LF_1RD1RG_0RE0LE_1LF0RC_0LA---_0RC0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2357_09 : ~halts (TM_from_str "1RB0RD_0RC0RF_1LD1RG_0LE0RE_1RF0LC_0RA1LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LF_1RD1LG_0RE0LE_1LF0RC_0LA1RE_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2357_10 : ~halts (TM_from_str "1RB0RD_1LC0RA_0LF0LD_1LE0RA_1LB0LG_1RA---_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_0RF0RD_1RE0LA_1RB0RG_1LA---_0RC1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2357_11 : ~halts (TM_from_str "1RB0RD_1LC0RD_0LA0LD_0RE0LF_1RA0RG_0LC1LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LD_0RA0RD_0LE0RF_1LA0LG_0RC1RE_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2357_12 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_1RF0LD_0RG1LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RD_1LA0RC_1LF0RD_0LG1RA_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2357_13 : ~halts (TM_from_str "1RB0RD_1LC1LA_1RE1LA_---0RE_0LF1LE_1RG0LG_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RA_1LE1RA_---0LE_0RF1RE_1LG0RG_0LB1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2357_14 : ~halts (TM_from_str "1RB0RD_1LC1LB_1RA0LB_0RE1RD_1LF1RC_1LG0RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RB_1LA0RB_0LE1LD_1RF1LC_1RG0LD_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2357_15 : ~halts (TM_from_str "1RB0RD_1LC1RE_0LA1RD_0LE1LB_0RB1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_0RA1LD_0RE1RB_0LB1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2357_16 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LC_1RA0LB_1LE0RF_1RG1RB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RC_1LA0RB_1RE0LF_1LG1LB_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2357_17 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_0RF1RB_0LB0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RD_1LA0RC_0LF1LB_0RB0LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2357_18 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_0RF1RB_1RG1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RD_1LA0RC_0LF1LB_1LG1LA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2357_19 : ~halts (TM_from_str "1RB0RD_1RC---_1RD1LD_0LE1LD_1RF0LF_0RG1LA_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1LD1RD_0RE1RD_1LF0RF_0LG1RA_1RB1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2357_20 : ~halts (TM_from_str "1RB0RD_1RC0LB_1LD1RE_1LB1LD_1RF0RA_0RC0RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RB_1RD1LE_1RB1RD_1LF0LA_0LC0LG_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2357_21 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LD0RE_1LB1LD_1RG1RF_1RA1LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RF_1RD0LE_1RB1RD_1LG1LF_1LA1RA_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2357_22 : ~halts (TM_from_str "1RB0RD_1RC0LF_1RD0RG_1LE1RD_0LG1LF_---1LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RF_1LD0LG_1RE1LD_0RG1RF_---1RG_1LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2357_23 : ~halts (TM_from_str "1RB0RD_1RC1RF_0RD1LE_1RE1RA_0LF1LG_---0LG_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0LD1RE_1LE1LA_0RF1RG_---0RG_1RC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2357_24 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LA1LE_0LA1RE_1LC0LC_1RG0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_1RA1RE_0RA1LE_1RC0RC_1LG0LB_---1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
