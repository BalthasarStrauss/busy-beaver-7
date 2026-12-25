(* CTL7D_865.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 865) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_865_00 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LA0LC_0LE0RG_1RF1RC_1RA---_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_1RA0RC_0RE0LG_1LF1LC_1LA---_0LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_865_01 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LA0LC_0LE0RG_1RF1RF_1RA---_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_1RA0RC_0RE0LG_1LF1LF_1LA---_0LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_865_02 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LA0LC_1LE0RE_0RF0LF_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_1RA0RC_1RE0LE_0LF0RF_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_865_03 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LD1LB_0RE0RG_0LA0RF_1LA1RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_1RD1RB_0LE0LG_0RA0LF_1RA1LE_---0RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_865_04 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LD1LC_1RE0LE_1RF0LA_0RA0RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_1RD1RC_1LE0RE_1LF0RA_0LA0LG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_865_05 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LD1RA_0LF1RE_0RB0LE_0RA0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_1RD1LA_0RF1LE_0LB0RE_0LA0RG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_865_06 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LD1RA_0LF1RE_0RB0LE_0RA1LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_1RD1LA_0RF1LE_0LB0RE_0LA1RG_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_865_07 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LE0LD_0RB1LF_1LF0LG_0RA0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_1RE0RD_0LB1RF_1RF0RG_0LA0RC_---1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_865_08 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LG0RA_1LE0RC_1LF---_0LB0LE_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_1RG0LA_1RE0LC_1RF---_0RB0RE_0LA0LB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_865_09 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LG0RA_1LE0RC_1LF---_0LB0LE_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_1RG0LA_1RE0LC_1RF---_0RB0RE_1LB0LB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_865_10 : ~halts (TM_from_str "1RB1LA_1LC0RD_1LG1LD_1RE0LF_0RF0LA_1LC0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_1RG1RD_1LE0RF_0LF0RA_1RC0LA_---0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_865_11 : ~halts (TM_from_str "1RB1LA_1LC0RD_1RD1LC_0RE0LA_1RF0LC_0RB1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_1LD1RC_0LE0RA_1LF0RC_0LB1LG_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_865_12 : ~halts (TM_from_str "1RB1LA_1LC0RD_1RE0LD_1RC0LA_1RF0RD_1RG0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_1LE0RD_1LC0RA_1LF0LD_1LG0RC_0RA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_865_13 : ~halts (TM_from_str "1RB1LA_1LC0RD_1RF0LD_1RE0LC_1RB---_1RG1RC_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LD_1LF0RD_1LE0RC_1LB---_1LG1LC_0RA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_865_14 : ~halts (TM_from_str "1RB1LA_1LC0RE_---0LD_1LA1LG_1RF0LG_1RB0RE_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_---0RD_1RA1RG_1LF0RG_1LB0LE_1RE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_865_15 : ~halts (TM_from_str "1RB1LA_1LC0RE_---1LD_1RB0LF_1RD1RE_0LA1LG_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_---1RD_1LB0RF_1LD1LE_0RA1RG_1RC1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_865_16 : ~halts (TM_from_str "1RB1LA_1LC0RE_0LD0LC_0LE1RD_1RF0LA_1RG---_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_0RD0RC_0RE1LD_1LF0RA_1LG---_0LD0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_865_17 : ~halts (TM_from_str "1RB1LA_1LC0RE_0LD0LC_1LA0LB_1RF1RA_1RB0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_0RD0RC_1RA0RB_1LF1LA_1LB0LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_865_18 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LA0LD_0LC0LF_0RA1RF_1LD0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RA0RD_0RC0RF_0LA1LF_1RD0LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_865_19 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LA1LD_0LC0LG_1LC0RF_0LA1RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RA1RD_0RC0RG_1RC0LF_0RA1LB_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_865_20 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LA1LD_0LC1LF_1LF0RG_1RA---_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RA1RD_0RC1RF_1RF0LG_1LA---_0RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_865_21 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LA1LD_0LC1LG_1LC0RF_0LA1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RA1RD_0RC1RG_1RC0LF_0RA1LB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_865_22 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LD0LB_0RA0LF_1LB0RA_0LG---_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RD0RB_0LA0RF_1RB0LA_0RG---_1LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_865_23 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LD0LB_0RA1LF_1LB0RA_0LG---_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RD0RB_0LA1RF_1RB0LA_0RG---_0LC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_865_24 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LD0LB_1RB1LF_0LD0RA_1LG---_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RD0RB_1LB1RF_0RD0LA_1RG---_0LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
