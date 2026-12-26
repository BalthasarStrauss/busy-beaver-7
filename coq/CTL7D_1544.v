(* CTL7D_1544.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1544) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1544_00 : ~halts (TM_from_str "1RB1RC_0LA1RE_1RD---_1RE1RD_1LF0RA_0RB0LG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1LE_1LD---_1LE1LD_1RF0LA_0LB0RG_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1544_01 : ~halts (TM_from_str "1RB1RC_0LC0RE_1LA1LD_1LE0LG_1RF0LB_0RB0RF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LE_1RA1RD_1RE0RG_1LF0RB_0LB0LF_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1544_02 : ~halts (TM_from_str "1RB1RC_0LC1LB_1RE0LD_1LE1LB_0RA1LF_---1LG_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1RB_1LE0RD_1RE1RB_0LA1RF_---1RG_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1544_03 : ~halts (TM_from_str "1RB1RC_0LC1LD_0RF0RD_1LE1RC_1LB0LD_1RG0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1RD_0LF0LD_1RE1LC_1RB0RD_1LG0LD_---0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1544_04 : ~halts (TM_from_str "1RB1RC_0RC0RF_1RD0RA_1LE1LD_1LB0LB_1RG0LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LF_1LD0LA_1RE1RD_1RB0RB_1LG0RD_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1544_05 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RF_1RA0LE_1LC0LF_1RE0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LG_1RD0LF_1LA0RE_1RC0RF_1LE0RD_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1544_06 : ~halts (TM_from_str "1RB1RC_0RC1LA_1LD0RF_1LE1LA_1RF0LD_0RG1RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RA_1RD0LF_1RE1RA_1LF0RD_0LG1LA_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1544_07 : ~halts (TM_from_str "1RB1RC_0RC1RB_1LD1RC_1LA1LE_---1LF_0LG0LD_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1LB_1RD1LC_1RA1RE_---1RF_0RG0RD_1RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1544_08 : ~halts (TM_from_str "1RB1RC_1LA0LC_0RG1LD_0RA0LE_1LF---_0LD1LA_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RC_0LG1RD_0LA0RE_1RF---_0RD1RA_0LD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1544_09 : ~halts (TM_from_str "1RB1RC_1LA0RA_0RB0LD_0LG1LE_0LF---_1LC1RC_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LA_0LB0RD_0RG1RE_0RF---_1RC1LC_1RF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1544_10 : ~halts (TM_from_str "1RB1RC_1LA0RG_1RF0LD_0RE0LE_1LF1LC_1RA1RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LG_1LF0RD_0LE0RE_1RF1RC_1LA1LE_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1544_11 : ~halts (TM_from_str "1RB1RC_1LA1LC_0LD0RD_1RE0LE_1RF1LG_1LB0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RC_0RD0LD_1LE0RE_1LF1RG_1RB0RC_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1544_12 : ~halts (TM_from_str "1RB1RC_1LB0RA_1LD1LF_---1RE_1LA1LC_1LG0LE_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB0LA_1RD1RF_---1LE_1RA1RC_1RG0RE_1RE1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1544_13 : ~halts (TM_from_str "1RB1RC_1LB0RA_1RD0LE_1LC0LC_0RG1LF_0LC1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB0LA_1LD0RE_1RC0RC_0LG1RF_0RC1RG_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1544_14 : ~halts (TM_from_str "1RB1RC_1LC0LC_1RD1LB_1RF1RE_0RA1RE_---1RG_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RC_1LD1RB_1LF1LE_0LA1LE_---1LG_0LC1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1544_15 : ~halts (TM_from_str "1RB1RC_1LC0LF_0RD0LD_1LE0RG_1LF0LB_1RA0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RF_0LD0RD_1RE0LG_1RF0RB_1LA0RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1544_16 : ~halts (TM_from_str "1RB1RC_1LC0LG_0RD1LB_---1RE_0RA1RF_1RA1LC_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RG_0LD1RB_---1LE_0LA1LF_1LA1RC_1LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1544_17 : ~halts (TM_from_str "1RB1RC_1LC1RC_1LE1RD_0RE0RB_---0LF_1RG0LA_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LC_1RE1LD_0LE0LB_---0RF_1LG0RA_1LG1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1544_18 : ~halts (TM_from_str "1RB1RC_1LC1RG_1RA1LD_1LE0LB_1RF0LF_---0LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LG_1LA1RD_1RE0RB_1LF0RF_---0RD_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1544_19 : ~halts (TM_from_str "1RB1RC_1LC1RG_1RD0LB_1LE0RC_---0LF_1LG0LA_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LG_1LD0RB_1RE0LC_---0RF_1RG0RA_1LA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1544_20 : ~halts (TM_from_str "1RB1RC_1RC---_0RD0RD_1LD0LE_1RG0LF_1LE0LE_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_0LD0LD_1RD0RE_1LG0RF_1RE0RE_1LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1544_21 : ~halts (TM_from_str "1RB1RC_1RC---_1LD0RF_0LG1LE_1LG0LA_1RA1RD_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1RD0LF_0RG1RE_1RG0RA_1LA1LD_0LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1544_22 : ~halts (TM_from_str "1RB1RC_1RC---_1LD1RG_0LE0RE_1LF1LE_0RC0LF_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1RD1LG_0RE0LE_1RF1RE_0LC0RF_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1544_23 : ~halts (TM_from_str "1RB1RC_1RC0LF_1LD0RF_1RE0LE_1RB0LD_1RA0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RF_1RD0LF_1LE0RE_1LB0RD_1LA0LG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1544_24 : ~halts (TM_from_str "1RB1RC_1RC0RC_1LD1RA_1LF0LE_1LB1LD_1LG1LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LC_1RD1LA_1RF0RE_1RB1RD_1RG1RE_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
