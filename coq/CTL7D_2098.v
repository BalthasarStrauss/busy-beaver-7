(* CTL7D_2098.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2098) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2098_00 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RE0LD_0LB0LC_1RF0RB_1LD---_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1LE0RD_0RB0RC_1LF0LB_1RD---_1LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2098_01 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RE0LD_0RC0LB_0RF1RD_1LA---_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1LE0RD_0LC0RB_0LF1LD_1RA---_0LD0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2098_02 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RE0LD_0RC0LB_1RF1RD_1LD---_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1LE0RD_0LC0RB_1LF1LD_1RD---_0LD0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2098_03 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RE0LD_0RC0LB_1RF1RD_1RA---_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1LE0RD_0LC0RB_1LF1LD_1LA---_0LD0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2098_04 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RE0LD_0RE0LC_1LF0RB_0LB0LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1LE0RD_0LE0RC_1RF0LB_0RB0RF_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2098_05 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RE0LD_0RE0LC_1LF0RB_0LB0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1LE0RD_0LE0RC_1RF0LB_0RB0RF_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2098_06 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RE0LD_1LC1RB_1LF1LE_1RB0LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1LE0RD_1RC1LB_1RF1RE_1LB0RE_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2098_07 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RE0LD_1RE0LC_1LF0RB_0LB0LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1LE0RD_1LE0RC_1RF0LB_0RB0RF_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2098_08 : ~halts (TM_from_str "1RB1RG_1LC1RB_---0LD_0LE1LE_1LF0LB_1RA0RD_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LB_---0RD_0RE1RE_1RF0RB_1LA0LD_0LF0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2098_09 : ~halts (TM_from_str "1RB1RG_1LC1RB_---0LD_1LE0LA_1RF0RA_0LA0RE_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LB_---0RD_1RE0RA_1LF0LA_0RA0LE_1RD0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2098_10 : ~halts (TM_from_str "1RB1RG_1LC1RB_---0LD_1LE0LA_1RF0RA_1LD0RE_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LB_---0RD_1RE0RA_1LF0LA_1RD0LE_1RD0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2098_11 : ~halts (TM_from_str "1RB1RG_1LC1RB_---0LD_1LE0LA_1RF0RA_1RD0RE_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LB_---0RD_1RE0RA_1LF0LA_1LD0LE_1RD0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2098_12 : ~halts (TM_from_str "1RB1RG_1LC1RB_0RE1LD_1LB0LC_0LB0RF_1RA1RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LB_0LE1RD_1RB0RC_0RB0LF_1LA1LE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2098_13 : ~halts (TM_from_str "1RB1RG_1LC1RB_0RE1LD_1LB0LC_0LB0RF_1RA1RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LB_0LE1RD_1RB0RC_0RB0LF_1LA1LE_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2098_14 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RA0LD_0LE0LB_1RF0RC_1RC0LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LB_1LA0RD_0RE0RB_1LF0LC_1LC0RA_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2098_15 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RD0LD_1LE0RB_1RF0LG_---1RA_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LB_1LD0RD_1RE0LB_1LF0RG_---1LA_1RF0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2098_16 : ~halts (TM_from_str "1RB1RG_1LC1RB_1RF1LD_0LE1LG_1LC0LE_---0RB_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LB_1LF1RD_0RE1RG_1RC0RE_---0LB_1RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2098_17 : ~halts (TM_from_str "1RB1RG_1LC1RC_0LG1RD_0RA1RE_1LF1LA_---1LE_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LC_0RG1LD_0LA1LE_1RF1RA_---1RE_0LD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2098_18 : ~halts (TM_from_str "1RB1RG_1LC1RC_0RA0LD_0LE0LD_0LF0RD_1RF0LB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LC_0LA0RD_0RE0RD_0RF0LD_1LF0RB_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2098_19 : ~halts (TM_from_str "1RB1RG_1LC1RC_0RA1RD_1LE1LB_0LF0LE_0LB1LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LC_0LA1LD_1RE1RB_0RF0RE_0RB1RE_0LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2098_20 : ~halts (TM_from_str "1RB1RG_1LC1RC_1RA0RD_1RF1LE_1LD1LC_0RA0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LC_1LA0LD_1LF1RE_1RD1RC_0LA0RG_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2098_21 : ~halts (TM_from_str "1RB1RG_1LC1RD_---1LA_0RA0LE_0LG1LF_1LD0LD_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_---1RA_0LA0RE_0RG1RF_1RD0RD_0LA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2098_22 : ~halts (TM_from_str "1RB1RG_1LC1RD_0LA1RD_0RB1LE_---0LF_1RD0LD_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_0RA1LD_0LB1RE_---0RF_1LD0RD_0RG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2098_23 : ~halts (TM_from_str "1RB1RG_1LC1RD_0LE0LD_0RC---_1LF1RA_1RG0LB_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_0RE0RD_0LC---_1RF1LA_1LG0RB_0LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2098_24 : ~halts (TM_from_str "1RB1RG_1LC1RD_0LF0RB_1RE0RF_0RF0RG_0RB1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LD_0RF0LB_1LE0LF_0LF0LG_0LB1RA_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
