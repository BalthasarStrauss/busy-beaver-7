(* CTL7D_1220.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1220) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1220_00 : ~halts (TM_from_str "1RB0RG_1LC1LB_0LD1RC_1RF0LE_0RF1LB_0RA---_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_0RD1LC_1LF0RE_0LF1RB_0LA---_1LD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1220_01 : ~halts (TM_from_str "1RB0RG_1LC1LC_1LD0LB_1RE0LC_0LF0RD_1RA0RF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RC_1RD0RB_1LE0RC_0RF0LD_1LA0LF_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1220_02 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RA0LD_1RE0LG_1RF0RD_---1RC_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RD_1LA0RD_1LE0RG_1LF0LD_---1LC_1RD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1220_03 : ~halts (TM_from_str "1RB0RG_1LC1LE_1RD0LB_1RC0RA_0LF0LE_1RD0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RE_1LD0RB_1LC0LA_0RF0RE_1LD0LD_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1220_04 : ~halts (TM_from_str "1RB0RG_1LC1LF_1RD0LB_---0RE_0RF1RA_1LB1LB_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RF_1LD0RB_---0LE_0LF1LA_1RB1RB_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1220_05 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LC_1LE1LD_0LF0LE_1RA---_0RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RD0RC_1RE1RD_0RF0RE_1LA---_0LE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1220_06 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RF1LD_1LE0LD_1LC0RD_---1RA_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_0LF1RD_1RE0RD_1RC0LD_---1LA_0LB0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1220_07 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RE0LD_1LB1RF_0RF0LE_0RA1RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1LE0RD_1RB1LF_0LF0RE_0LA1LD_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1220_08 : ~halts (TM_from_str "1RB0RG_1LC1RF_0RC0LD_1LE1LB_0RB0LB_0RA---_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_0LC0RD_1RE1RB_0LB0RB_0LA---_1RB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1220_09 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE0LD_1LC0LC_1LB0RC_1LB1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LE0RD_1RC0RC_1RB0LC_1RB1LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1220_10 : ~halts (TM_from_str "1RB0RG_1RC---_1LD0RE_1LF0LC_1LC0LD_1RA1RD_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD0LE_1RF0RC_1RC0RD_1LA1LD_1LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1220_11 : ~halts (TM_from_str "1RB0RG_1RC---_1RD1RC_0LE0RA_0LG1LF_0RG1LE_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1LD1LC_0RE0LA_0RG1RF_0LG1RE_0LB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1220_12 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0LA_0LF0LE_0LC1LE_0RA0LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0RA_0RF0RE_0RC1RE_0LA0RD_0RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1220_13 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0LE_0LF0LC_0LD1LD_1RA0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0RE_0RF0RC_0RD1RD_1LA0RA_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1220_14 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD1RB_0LE0LD_1LF0RC_1RA0LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD1LB_0RE0RD_1RF0LC_1LA0RC_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1220_15 : ~halts (TM_from_str "1RB0RG_1RC0RG_1RD0LE_1RE0RA_1LF0LC_1LC0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LG_1LD0RE_1LE0LA_1RF0RC_1RC0RF_1LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1220_16 : ~halts (TM_from_str "1RB0RG_1RC1LB_1LD1RA_0RE0LD_1LF0LC_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RB_1RD1LA_0LE0RD_1RF0RC_1LG1RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1220_17 : ~halts (TM_from_str "1RB0RG_1RC1LD_1LD0RA_1LG0LE_0RD0LF_1LG---_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RD_1RD0LA_1RG0RE_0LD0RF_1RG---_1RB0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1220_18 : ~halts (TM_from_str "1RB0RG_1RC1LG_1LD1RA_1LE0LD_1LF1LE_1RC---_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RG_1RD1LA_1RE0RD_1RF1RE_1LC---_1LA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1220_19 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD1RE_0RF0LE_1RA0LF_0LC1RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD1LE_0LF0RE_1LA0RF_0RC1LD_1RC---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1220_20 : ~halts (TM_from_str "1RB0RG_1RC1RF_1RD0RF_1LE0RB_1LG0LB_0LG---_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LF_1LD0LF_1RE0LB_1RG0RB_0RG---_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1220_21 : ~halts (TM_from_str "1RB1LA_0LA0LC_1LE1LD_1RE1LF_---0RF_1RG1LB_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA0RC_1RE1RD_1LE1RF_---0LF_1LG1RB_0LB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1220_22 : ~halts (TM_from_str "1RB1LA_0LA0RC_1LD0RA_1LE0LG_1RF0LD_---0RD_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA0LC_1RD0LA_1RE0RG_1LF0RD_---0LD_1LA1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1220_23 : ~halts (TM_from_str "1RB1LA_0LA0RC_1RD1LB_1LB1RE_0RF1RG_---0RG_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA0LC_1LD1RB_1RB1LE_0LF1LG_---0LG_1LB1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1220_24 : ~halts (TM_from_str "1RB1LA_0LA1RC_1LD1LF_---0RE_1RA0LF_1RG0LC_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1RD1RF_---0LE_1LA0RF_1LG0RC_1LE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
