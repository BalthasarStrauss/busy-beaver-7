(* CTL7D_1456.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1456) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1456_00 : ~halts (TM_from_str "1RB0RE_0RC---_1RD0RC_1LE0LF_1RA0LD_1LG1LD_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1LD0LC_1RE0RF_1LA0RD_1RG1RD_0RC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1456_01 : ~halts (TM_from_str "1RB0RE_0RC0RA_1LD1RC_0RE1LF_1RG0LF_1LE0LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LA_1RD1LC_0LE1RF_1LG0RF_1RE0RD_---0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1456_02 : ~halts (TM_from_str "1RB0RE_0RC0RG_1LD---_1LE0LE_1RF0LD_1RA0RE_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LG_1RD---_1RE0RE_1LF0RD_1LA0LE_0RE0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1456_03 : ~halts (TM_from_str "1RB0RE_0RC1LD_0LC1LA_---0LE_1RF0LF_1RG1LD_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RD_0RC1RA_---0RE_1LF0RF_1LG1RD_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1456_04 : ~halts (TM_from_str "1RB0RE_0RC1RB_1RD1RG_1LE0LA_0LF0LD_1LA0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LB_1LD1LG_1RE0RA_0RF0RD_1RA0LE_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1456_05 : ~halts (TM_from_str "1RB0RE_0RC1RF_1LD0LD_1LA1LC_---1RC_0RB1RG_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LF_1RD0RD_1RA1RC_---1LC_0LB1LG_1RE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1456_06 : ~halts (TM_from_str "1RB0RE_1LB1LC_1LD1LF_1RA0RE_1RD0LE_---0LG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB1RC_1RD1RF_1LA0LE_1LD0RE_---0RG_0LC0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1456_07 : ~halts (TM_from_str "1RB0RE_1LC---_1RE0LD_1LC1LD_0RG1RF_0RA0LF_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1LE0RD_1RC1RD_0LG1LF_0LA0RF_1RG0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1456_08 : ~halts (TM_from_str "1RB0RE_1LC0LA_0LG0LD_1LE1LB_1RF0LB_1RA0RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_0RG0RD_1RE1RB_1LF0RB_1LA0LF_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1456_09 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RA0LD_0LB0LF_0RC1RE_0RA0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1LA0RD_0RB0RF_0LC1LE_0LA0RG_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1456_10 : ~halts (TM_from_str "1RB0RE_1LC0LD_1LF1LD_0RE---_1RG0LC_0LE1LB_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RD_1RF1RD_0LE---_1LG0RC_0RE1RB_0LA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1456_11 : ~halts (TM_from_str "1RB0RE_1LC0LD_1RF1LA_---1LE_1LC0RG_0RB0RA_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RD_1LF1RA_---1RE_1RC0LG_0LB0LA_0LC1LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1456_12 : ~halts (TM_from_str "1RB0RE_1LC0LE_---0LD_1RE0LG_1LF1RG_0LA1RB_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_---0RD_1LE0RG_1RF1LG_0RA1LB_0LE1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1456_13 : ~halts (TM_from_str "1RB0RE_1LC0LE_1LD1RC_0RB0LE_1RF0LC_1RA0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_1RD1LC_0LB0RE_1LF0RC_1LA0LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1456_14 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LA1LD_0LC0LF_1RA1RG_0LD---_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RA1RD_0RC0RF_1LA1LG_0RD---_0RA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1456_15 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD0LC_1RB0LA_0LC0RF_0RG---_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD0RC_1LB0RA_0RC0LF_0LG---_1LD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1456_16 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD1LC_1RB0LG_0LF1LE_1RD1LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD1RC_1LB0RG_0RF1RE_1LD1RC_---0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1456_17 : ~halts (TM_from_str "1RB0RE_1LC0RD_0RA0LD_1LB1LE_0RC1LF_1RG---_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_0LA0RD_1RB1RE_0LC1RF_1LG---_0LC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1456_18 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD1LC_1RA0LF_0RG1RB_0LC1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1RD1RC_1LA0RF_0LG1LB_0RC1RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1456_19 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RD1LD_1RA0LF_0RB1RF_0RG0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1LD1RD_1LA0RF_0LB1LF_0LG0RD_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1456_20 : ~halts (TM_from_str "1RB0RE_1LC0RF_1RA0LD_0LC1LB_0RF1RF_1RB0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1LA0RD_0RC1RB_0LF1LF_1LB0RG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1456_21 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RA0LD_0LC1LB_0RG1RF_1RB---_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1LA0RD_0RC1RB_0LG1LF_1LB---_1LB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1456_22 : ~halts (TM_from_str "1RB0RE_1LC1LB_---0LD_1LE0LF_1RA1LE_1LG1LC_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_---0RD_1RE0RF_1LA1RE_1RG1RC_1LF1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1456_23 : ~halts (TM_from_str "1RB0RE_1LC1LE_1LD0LB_1RB---_1LB1RF_1LF0RG_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RE_1RD0RB_1LB---_1RB1LF_1RF0LG_1LE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1456_24 : ~halts (TM_from_str "1RB0RE_1LC1LG_1RD1LC_1RA1LA_1RG0LF_1LE1LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_1LD1RC_1LA1RA_1LG0RF_1RE1RB_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
