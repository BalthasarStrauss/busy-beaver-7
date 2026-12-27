(* CTL7D_4417.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4417) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4417_00 : ~halts (TM_from_str "1RB0LF_1RC0RC_0RD0LG_1RE0RF_1LA0RD_0LE0LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_0LD0RG_1LE0LF_1RA0LD_0RE0RC_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4417_01 : ~halts (TM_from_str "1RB0LG_0LC0RB_1RA1LD_1LE0LA_1LB0LF_---0RB_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LB_1LA1RD_1RE0RA_1RB0RF_---0LB_0LD1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4417_02 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD1RA_1LE---_0LF0RE_0RD1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LB_1LD1LA_1RE---_0RF0LE_0LD1RG_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4417_03 : ~halts (TM_from_str "1RB0LG_1RC0RE_0LC0LD_1LF1LA_1LD0RB_1RF1LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LE_0RC0RD_1RF1RA_1RD0LB_1LF1RA_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4417_04 : ~halts (TM_from_str "1RB0RA_0RC0LD_0LD0RA_0LE1LE_1LE0LF_0LG1LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RD_0RD0LA_0RE1RE_1RE0RF_0RG1RF_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4417_05 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LE0LD_1RC0LC_0RG0LF_1LD0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1RE0RD_1LC0RC_0LG0RF_1RD0RG_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4417_06 : ~halts (TM_from_str "1RB0RA_1RC0LG_0LD1LG_1LD0LE_0LF1LE_1RA---_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RG_0RD1RG_1RD0RE_0RF1RE_1LA---_0LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4417_07 : ~halts (TM_from_str "1RB0RB_1LC0RG_1LG0LD_1LE1LD_1LF---_1LC1RF_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_1RG0RD_1RE1RD_1RF---_1RC1LF_1LA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4417_08 : ~halts (TM_from_str "1RB0RB_1RC---_1LD0LF_1RA0LE_0LE1LF_0LC1RG_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC---_1RD0RF_1LA0RE_0RE1RF_0RC1LG_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4417_09 : ~halts (TM_from_str "1RB0RD_1RC1RB_0RD1RF_1LE0LA_0LF---_0RB0LG_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LB_0LD1LF_1RE0RA_0RF---_0LB0RG_0RB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4417_10 : ~halts (TM_from_str "1RB0RE_1LC0LB_1LD1LD_1RA---_0RE0RF_1LG0LC_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1RD1RD_1LA---_0LE0LF_1RG0RC_0RG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4417_11 : ~halts (TM_from_str "1RB0RE_1LC0LF_1LG1RD_0RD1RE_1LF0LC_---1LA_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RF_1RG1LD_0LD1LE_1RF0RC_---1RA_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4417_12 : ~halts (TM_from_str "1RB0RF_0LC0LB_0RE1LD_1LB1LG_1RA0RA_---1LC_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RB_0LE1RD_1RB1RG_1LA0LA_---1RC_1RG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4417_13 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LG0LD_1RA0LE_0RG0LF_0RC1LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0RG0RD_1LA0RE_0LG0RF_0LC1RC_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4417_14 : ~halts (TM_from_str "1RB1LB_1LA1LC_1LF0RD_1RE1LD_---1RC_1RE0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA1RC_1RF0LD_1LE1RD_---1LC_1LE0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4417_15 : ~halts (TM_from_str "1RB1LB_1LA1LC_1LF0RD_1RE1LD_---1RC_1RG0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA1RC_1RF0LD_1LE1RD_---1LC_1LG0RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4417_16 : ~halts (TM_from_str "1RB1LB_1RC0LE_0RD0LA_1LE0RF_0LA0LE_0LG---_0RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_0LD0RA_1RE0LF_0RA0RE_0RG---_0LG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4417_17 : ~halts (TM_from_str "1RB1LB_1RC1LC_1LD0RF_0RG0LE_0LA1LE_0RG1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RC_1RD0LF_0LG0RE_0RA1RE_0LG1RF_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4417_18 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD0RB_1LA0LC_0RG0RF_0RA0LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RD0LB_1RA0RC_0LG0LF_0LA0RF_---0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4417_19 : ~halts (TM_from_str "1RB1LD_0LC1LB_0RD1LA_1LE0RG_1RF0LB_---1RD_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1RB_0LD1RA_1RE0LG_1LF0RB_---1LD_1LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4417_20 : ~halts (TM_from_str "1RB1LE_1RC1LC_0RD0LA_1LA0RB_1LE0LF_0LG1LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RC_0LD0RA_1RA0LB_1RE0RF_0RG1RF_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4417_21 : ~halts (TM_from_str "1RB1LE_1RC1LC_1LD0RD_0RG0LA_0LF1LE_1RB1LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RC_1RD0LD_0LG0RA_0RF1RE_1LB1RB_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4417_22 : ~halts (TM_from_str "1RB1LF_0RC1LE_1LB1RD_0RE1RC_1LA0LB_1LD0LG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RE_1RB1LD_0LE1LC_1RA0RB_1RD0RG_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4417_23 : ~halts (TM_from_str "1RB1LG_1LC0LA_0RE0LD_1RC---_0RE1RF_1LA0LC_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_0LE0RD_1LC---_0LE1LF_1RA0RC_1LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4417_24 : ~halts (TM_from_str "1RB1LG_1RC0LC_1LD0RF_1LA0LE_0LA1LE_1RG0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RC_1RD0LF_1RA0RE_0RA1RE_1LG0RA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
