(* CTL7D_5026.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5026) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5026_00 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1LE0LG_1RA0LA_1LC0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1RE0RG_1LA0RA_1RC0LA_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5026_01 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1RE0LA_1RF1RD_0LA0RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1LE0RA_1LF1LD_0RA0LG_---0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5026_02 : ~halts (TM_from_str "1RB0RA_1LC1RF_1LD0LC_1RE0LA_1RF1RD_0LG1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LF_1RD0RC_1LE0RA_1LF1LD_0RG1LG_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5026_03 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LD0LC_0LE0LA_0RF---_1RG0RA_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RD0RC_0RE0RA_0LF---_1LG0LA_0RA1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5026_04 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LD0LC_0LE0LA_0RF---_1RG0RA_0LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RD0RC_0RE0RA_0LF---_1LG0LA_0RF1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5026_05 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LD0LC_1RE0LA_1RG1RF_1RE---_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RD0RC_1LE0RA_1LG1LF_1LE---_0RA1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5026_06 : ~halts (TM_from_str "1RB0RA_1RC0LD_1LD0RE_0LE0LC_1RF0LF_0RA1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RD_1RD0LE_0RE0RC_1LF0RF_0LA1RG_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5026_07 : ~halts (TM_from_str "1RB0RA_1RC1LC_1LD0LA_0RE0LD_1LF1RG_0LC1LB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RC_1RD0RA_0LE0RD_1RF1LG_0RC1RB_1LE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5026_08 : ~halts (TM_from_str "1RB0RA_1RC1RB_1LD1RA_1RE0LD_1LF0RC_---0LG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LB_1RD1LA_1LE0RD_1RF0LC_---0RG_1RD0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5026_09 : ~halts (TM_from_str "1RB0RB_0LC0RA_1RA1LD_0LE0LF_0LC0LG_1LC---_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0LA_1LA1RD_0RE0RF_0RC0RG_1RC---_1RE1RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5026_10 : ~halts (TM_from_str "1RB0RB_0LC1RD_1RA1LC_0RF0LE_0LG1LD_1LB1LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LD_1LA1RC_0LF0RE_0RG1RD_1RB1RC_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5026_11 : ~halts (TM_from_str "1RB0RB_0RC0LG_1LD1LF_1LE1LC_1LF0LC_1RA0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RG_1RD1RF_1RE1RC_1RF0RC_1LA0RE_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5026_12 : ~halts (TM_from_str "1RB0RB_1LC0LG_1LE1LD_0LB1LC_1LF---_0RG0LC_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RG_1RE1RD_0RB1RC_1RF---_0LG0RC_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5026_13 : ~halts (TM_from_str "1RB0RB_1LC0RA_1RB0LD_1LE0LG_0LF0RF_0RG0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LA_1LB0RD_1RE0RG_0RF0LF_0LG0RD_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5026_14 : ~halts (TM_from_str "1RB0RB_1LC0RE_0RF0LD_1RA0LF_1RD1LC_0LA0LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_0LF0RD_1LA0RF_1LD1RC_0RA0RG_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5026_15 : ~halts (TM_from_str "1RB0RB_1LC0RE_0RF0LD_1RA0LF_1RD1RA_0LA0LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_0LF0RD_1LA0RF_1LD1LA_0RA0RG_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5026_16 : ~halts (TM_from_str "1RB0RB_1LC1RA_---1LD_0RE1LG_1LA0LF_0LD1RG_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_---1RD_0LE1RG_1RA0RF_0RD1LG_0RE0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5026_17 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LF0LD_0RD1LE_0LB0LG_1LA0LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1RF0RD_0LD1RE_0RB0RG_1RA0RC_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5026_18 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RG1LD_1LE0LC_0LF0LE_1LG1RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_1LG1RD_1RE0RC_0RF0RE_1RG1LA_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5026_19 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LD0LB_1LE1RG_1LF1LC_0RA0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1RD0RB_1RE1LG_1RF1RC_0LA0RG_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5026_20 : ~halts (TM_from_str "1RB0RB_1LC1RF_1RG0LD_1LE1LA_1RC0LB_0RC---_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1LG0RD_1RE1RA_1LC0RB_0LC---_0LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5026_21 : ~halts (TM_from_str "1RB0RB_1LC1RG_1LD0LC_1LE0LA_1RE0LF_---0RA_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_1RD0RC_1RE0RA_1LE0RF_---0LA_1LE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5026_22 : ~halts (TM_from_str "1RB0RB_1RC0LF_1LD0LG_---1LE_0RA0LB_1RG1LF_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RF_1RD0RG_---1RE_0LA0RB_1LG1RF_1LA1RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5026_23 : ~halts (TM_from_str "1RB0RB_1RC0RD_1LD1LF_1LG0LE_1LD1LB_---1LC_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0LD_1RD1RF_1RG0RE_1RD1RB_---1RC_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5026_24 : ~halts (TM_from_str "1RB0RB_1RC1LD_1LA0LD_0LC0RE_0LG1RF_1LG---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1RD_1RA0RD_0RC0LE_0RG1LF_1RG---_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
