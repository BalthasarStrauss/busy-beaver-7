(* CTL7D_5068.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5068) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5068_00 : ~halts (TM_from_str "1RB0RE_1RC0LE_1LD0LD_1RA0LC_1RF0RG_0RA0RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RE_1RD0RD_1LA0RC_1LF0LG_0LA0LD_0LC---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5068_01 : ~halts (TM_from_str "1RB0RE_1RC1LF_0RD1RG_0LE0RF_1RF---_0LB1LB_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RF_0LD1LG_0RE0LF_1LF---_0RB1RB_0LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5068_02 : ~halts (TM_from_str "1RB0RE_1RC1RA_1LD1LA_1LF0LC_---0LD_0LG0RB_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LA_1RD1RA_1RF0RC_---0RD_0RG0LB_1RA0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5068_03 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LD1RA_1LE0LD_0RF1LG_1LB1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LB_1RD1LA_1RE0RD_0LF1RG_1RB1RF_---0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5068_04 : ~halts (TM_from_str "1RB0RE_1RC1RB_1LD1RG_1LE0LE_1RF0LD_0RC0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LB_1RD1LG_1RE0RE_1LF0RD_0LC0LD_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5068_05 : ~halts (TM_from_str "1RB0RE_1RC1RC_1RD1RB_1LE0RA_1LF0LE_0LG0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LC_1LD1LB_1RE0LA_1RF0RE_0RG0RD_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5068_06 : ~halts (TM_from_str "1RB0RE_1RC1RD_1LB0RF_---0LA_1LC1LG_0RA1LG_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LD_1RB0LF_---0RA_1RC1RG_0LA1RG_1LF0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5068_07 : ~halts (TM_from_str "1RB0RF_0LB1RC_1LD1RA_0LF0LE_1RD1LC_1RA0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB1LC_1RD1LA_0RF0RE_1LD1RC_1LA0LG_1LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5068_08 : ~halts (TM_from_str "1RB0RF_0LB1RC_1LD1RG_0RF0LE_1LD1LF_1LE1RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RB1LC_1RD1LG_0LF0RE_1RD1RF_1RE1LA_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5068_09 : ~halts (TM_from_str "1RB0RF_0LC0RA_0LD1LD_1LE1RG_1LA0LB_0RE1LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LA_0RD1RD_1RE1LG_1RA0RB_0LE1RE_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5068_10 : ~halts (TM_from_str "1RB0RF_0LC0RD_1LD1RC_1RA0LE_0LB0LE_0RG1RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LD_1RD1LC_1LA0RE_0RB0RE_0LG1LC_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5068_11 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1LF_1RE0LD_1LC1LC_1RA0LG_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1RD1RF_1LE0RD_1RC1RC_1LA0RG_1RF0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5068_12 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD1LA_0LE1LE_1LA0LC_0LA1RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD1RA_0RE1RE_1RA0RC_0RA1LG_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5068_13 : ~halts (TM_from_str "1RB0RF_0RC0RG_1RD0LA_1LE0RA_1RE0LC_1LE1RF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LG_1LD0RA_1RE0LA_1LE0RC_1RE1LF_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5068_14 : ~halts (TM_from_str "1RB0RF_0RC0RG_1RD0LF_1RE1RA_1RF---_1LG0LD_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LG_1LD0RF_1LE1LA_1LF---_1RG0RD_1LD1RC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5068_15 : ~halts (TM_from_str "1RB0RF_0RC1RG_1RD0LF_1LE1LF_1RC0LD_1LD1RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LG_1LD0RF_1RE1RF_1LC0RD_1RD1LA_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5068_16 : ~halts (TM_from_str "1RB0RF_1LC---_1LF1LD_1RE1LC_0LD1LA_1RG0LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1RF1RD_1LE1RC_0RD1RA_1LG0RD_0LA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5068_17 : ~halts (TM_from_str "1RB0RF_1LC0LA_1LE0LD_0LC0LB_0RA1RE_0LG1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RA_1RE0RD_0RC0RB_0LA1LE_0RG1LG_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5068_18 : ~halts (TM_from_str "1RB0RF_1LC0LC_1RA1LD_1RE1LB_0LA1LD_0LE0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RC_1LA1RD_1LE1RB_0RA1RD_0RE0LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5068_19 : ~halts (TM_from_str "1RB0RF_1LC0RD_1RA1LA_1RC1RE_1RC---_0RC0LG_1LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LD_1LA1RA_1LC1LE_1LC---_0LC0RG_1RF1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5068_20 : ~halts (TM_from_str "1RB0RF_1LC0RF_---0LD_1LE1LB_0LF0LB_1RA0LG_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_---0RD_1RE1RB_0RF0RB_1LA0RG_1RF1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5068_21 : ~halts (TM_from_str "1RB0RF_1LC1LB_0RA0LD_0LE1LF_1RA1RC_1LE1LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_0LA0RD_0RE1RF_1LA1LC_1RE1RG_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5068_22 : ~halts (TM_from_str "1RB0RF_1LC1LF_0RE0LD_1LC1LB_0LB1RA_1LD0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RF_0LE0RD_1RC1RB_0RB1LA_1RD0LG_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5068_23 : ~halts (TM_from_str "1RB0RF_1LC1LG_0RD0LB_1LB1RE_1RF0RD_0RA1LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_0LD0RB_1RB1LE_1LF0LD_0LA1RD_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5068_24 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LC_1LE1LG_0LF---_1RA0LF_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RC_1RE1RG_0RF---_1LA0RF_1RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
