(* CTL7D_7031.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 7031) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7031_00 : ~halts (TM_from_str "1RB---_0RC0RG_1LD0LE_0LE1LE_1RF1LD_0RF1LG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1RD0RE_0RE1RE_1LF1RD_0LF1RG_1LB0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7031_01 : ~halts (TM_from_str "1RB---_1LC0RE_0RA1LD_1LE0LD_1RF0RC_0RG1RG_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0LA1RD_1RE0RD_1LF0LC_0LG1LG_1LD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7031_02 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_1LD0RB_---1LF_1RG0LF_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE1RA_1RD0LB_---1RF_1LG0RF_1RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7031_03 : ~halts (TM_from_str "1RB---_1LC1RF_0LC0LD_1RE1LG_1LE1RB_0RF0RB_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RC0RD_1LE1RG_1RE1LB_0LF0LB_0RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7031_04 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0RF_1LF1RE_1LE0RD_0LF1LB_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0LF_1RF1LE_1RE0LD_0RF1RB_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7031_05 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0LB_0LE0RF_1RF0LG_1LC0LB_0LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_0LD0RB_0RE0LF_1LF0RG_1RC0RB_0RA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7031_06 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0LE_1RC0RC_1LF0RA_1LD0LC_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0RE_1LC0LC_1RF0LA_1RD0RC_0LE1LF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7031_07 : ~halts (TM_from_str "1RB0LA_0LC---_1RC1LD_0LB1LE_1RA0RF_0RG0RF_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC---_1LC1RD_0RB1RE_1LA0LF_0LG0LF_1RG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7031_08 : ~halts (TM_from_str "1RB0LA_0LC0LE_1RD0RD_1LE0RG_0LF1LA_1LC---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0RE_1LD0LD_1RE0LG_0RF1RA_1RC---_0LG0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7031_09 : ~halts (TM_from_str "1RB0LA_0LC0LG_1RD0RB_1LE1RF_0LG1LC_1LF0RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0RG_1LD0LB_1RE1LF_0RG1RC_1RF0LD_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7031_10 : ~halts (TM_from_str "1RB0LA_1LB0LC_0LD0LG_1RE---_0RE1RF_1LC0LB_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_0RD0RG_1LE---_0LE1LF_1RC0RB_1RA1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7031_11 : ~halts (TM_from_str "1RB0LA_1LB0LC_0LD1LA_0LE0LC_1RF---_0RF1RG_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_0RD1RA_0RE0RC_1LF---_0LF1LG_1RC0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7031_12 : ~halts (TM_from_str "1RB0LA_1LC0LD_1LD0LC_0LE1LA_1RF---_0RF0RG_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_1RD0RC_0RE1RA_1LF---_0LF0LG_0LG1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7031_13 : ~halts (TM_from_str "1RB0LA_1LC0LE_0LE0LD_1RE---_1RF1LA_0LG0RB_1RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_0RE0RD_1LE---_1LF1RA_0RG0LB_1LF0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7031_14 : ~halts (TM_from_str "1RB0LA_1LC0LE_1LE0LD_0LE0LG_1RF1LA_0RF1RC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1RE0RD_0RE0RG_1LF1RA_0LF1LC_0RE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7031_15 : ~halts (TM_from_str "1RB0LA_1LC0LE_1RF0LD_0LE---_0LC1LA_0RF1RG_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1LF0RD_0RE---_0RC1RA_0LF1LG_1RE0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7031_16 : ~halts (TM_from_str "1RB0LA_1LC0LF_---0LD_1LE1RG_1LF0LC_1RG1LA_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_---0RD_1RE1LG_1RF0RC_1LG1RA_0LG1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7031_17 : ~halts (TM_from_str "1RB0LA_1LC0RG_0LG1LD_1RE---_1LC1RF_1LF0RE_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LG_0RG1RD_1LE---_1RC1LF_1RF0LE_0RC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7031_18 : ~halts (TM_from_str "1RB0LA_1RC0LC_1LD0LE_0LA0LC_0LF1LA_1RG---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RC_1RD0RE_0RA0RC_0RF1RA_1LG---_0LG1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7031_19 : ~halts (TM_from_str "1RB0LA_1RC0LC_1LD0LE_1LE0LC_1RF1LA_0RG1RC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RC_1RD0RE_1RE0RC_1LF1RA_0LG1LC_0LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_7031_20 : ~halts (TM_from_str "1RB0LA_1RC1RF_0RD0RG_0RE0LA_1LE1LF_0RD0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LF_0LD0LG_0LE0RA_1RE1RF_0LD0RA_---1LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7031_21 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LD1RC_0LE1RF_1RB1LA_0RB0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LD_1RD1LC_0RE1LF_1LB1RA_0LB0LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7031_22 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD0LA_0RE---_1LF0RG_0LF0LA_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD0RA_0LE---_1RF0LG_0RF0RA_1LE1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7031_23 : ~halts (TM_from_str "1RB0LC_0RC1LF_0LD0RD_1LE0LG_0RF1LC_---1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RF_0RD0LD_1RE0RG_0LF1RC_---1LA_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7031_24 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0LF_0LE1RD_---0RA_1LG1LE_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1LD0RF_0RE1LD_---0LA_1RG1RE_1RC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
