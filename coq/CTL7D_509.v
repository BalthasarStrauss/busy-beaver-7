(* CTL7D_509.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 509) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_509_00 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RB_---0LE_1LA1LF_1RC0LB_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_1RD0LB_---0RE_1RA1RF_1LC0RB_0RD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_509_01 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RB_---0LE_1LA1LF_1RE0LA_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_1RD0LB_---0RE_1RA1RF_1LE0RA_0RD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_509_02 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD0RB_---1LE_1LA1RF_1LD1LA_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_1RD0LB_---1RE_1RA1LF_1RD1RA_1RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_509_03 : ~halts (TM_from_str "1RB0LG_1RC1LB_1LD1RF_1LA0LE_0RA0LB_0RC1RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_1RD1LF_1RA0RE_0LA0RB_0LC1LC_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_509_04 : ~halts (TM_from_str "1RB0LG_1RC1LB_1RD0RF_1LE0LD_---0RC_1LF0LA_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RB_1LD0LF_1RE0RD_---0LC_1RF0RA_0LA0RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_509_05 : ~halts (TM_from_str "1RB0LG_1RC1LC_0RD0LB_1LE0LA_0RE1LF_0LA1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RC_0LD0RB_1RE0RA_0LE1RF_0RA1RG_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_509_06 : ~halts (TM_from_str "1RB0LG_1RC1LC_1LD0RF_---0LE_1LB0LE_0RE1RA_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RC_1RD0LF_---0RE_1RB0RE_0LE1LA_1RF1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_509_07 : ~halts (TM_from_str "1RB0LG_1RC1LD_0LB---_1LE0LB_1RF0LD_1RA1LG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RD_0RB---_1RE0RB_1LF0RD_1LA1RG_0LE1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_509_08 : ~halts (TM_from_str "1RB0LG_1RC1LD_1LB0RF_1RA1LE_0LA1LD_1RC1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RD_1RB0LF_1LA1RE_0RA1RD_1LC1LA_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_509_09 : ~halts (TM_from_str "1RB0LG_1RC1LE_0RD0LF_1RE0LD_0LF0RG_1LD1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RE_0LD0RF_1LE0RD_0RF0LG_1RD1RF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_509_10 : ~halts (TM_from_str "1RB0LG_1RC1LE_1RD---_1LE1LD_0RF0LB_0RA1RG_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RE_1LD---_1RE1RD_0LF0RB_0LA1LG_1LE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_509_11 : ~halts (TM_from_str "1RB0LG_1RC1LE_1RD0RA_1RE0LE_1LF0RA_0LA1LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RE_1LD0LA_1LE0RE_1RF0LA_0RA1RB_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_509_12 : ~halts (TM_from_str "1RB0LG_1RC1LE_1RD0RD_1LB0RA_---1LF_0LA1LB_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RE_1LD0LD_1RB0LA_---1RF_0RA1RB_1RF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_509_13 : ~halts (TM_from_str "1RB0LG_1RC1LE_1RD0RD_1LB0RA_---1LF_0LA1LB_1LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RE_1LD0LD_1RB0LA_---1RF_0RA1RB_1RF1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_509_14 : ~halts (TM_from_str "1RB0LG_1RC1LF_0LD0RG_1LB1RE_0RC---_0RA0LC_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RF_0RD0LG_1RB1LE_0LC---_0LA0RC_0RA1LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_509_15 : ~halts (TM_from_str "1RB0LG_1RC1LF_0RD---_1RE0RG_1LB1LD_0LB0RA_0LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RF_0LD---_1LE0LG_1RB1RD_0RB0LA_0RB1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_509_16 : ~halts (TM_from_str "1RB0LG_1RC1LF_1LD---_0RE1RD_1LF0RA_1LA0LB_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RF_1RD---_0LE1LD_1RF0LA_1RA0RB_1RA0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_509_17 : ~halts (TM_from_str "1RB0LG_1RC1LF_1LD---_0RE1RD_1LF0RA_1LA0LB_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RF_1RD---_0LE1LD_1RF0LA_1RA0RB_1RA0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_509_18 : ~halts (TM_from_str "1RB0LG_1RC1LF_1LD0RA_0LE0LE_0RE0LF_1LB1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RF_1RD0LA_0RE0RE_0LE0RF_1RB1RG_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_509_19 : ~halts (TM_from_str "1RB0LG_1RC1LF_1LD0RA_0RE0LE_0RD0LF_1LB1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RF_1RD0LA_0LE0RE_0LD0RF_1RB1RG_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_509_20 : ~halts (TM_from_str "1RB0LG_1RC1LF_1LD0RA_1LB0LE_0LA0LF_1LB1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RF_1RD0LA_1RB0RE_0RA0RF_1RB1RG_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_509_21 : ~halts (TM_from_str "1RB0LG_1RC1LF_1RD0RC_1RE0LF_1LB1LC_---1LA_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RF_1LD0LC_1LE0RF_1RB1RC_---1RA_0RB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_509_22 : ~halts (TM_from_str "1RB0LG_1RC1RA_0LD0RE_1LF1LE_0RG1LC_0LG---_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_0RD0LE_1RF1RE_0LG1RC_0RG---_1RB1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_509_23 : ~halts (TM_from_str "1RB0LG_1RC1RA_0LD0RE_1LF1LE_0RG1LC_1RG---_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_0RD0LE_1RF1RE_0LG1RC_1LG---_1RB1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_509_24 : ~halts (TM_from_str "1RB0LG_1RC1RA_0LD0RG_1LF1LE_1LC0LE_1RC---_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_0RD0LG_1RF1RE_1RC0RE_1LC---_1LC1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
