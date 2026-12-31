(* CTL7D_7041.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 7041) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7041_00 : ~halts (TM_from_str "1RB---_0LC0LE_0RB1RD_1LE1RA_0RG1LF_1LC0LF_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0RE_0LB1LD_1RE1LA_0LG1RF_1RC0RF_1LG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7041_01 : ~halts (TM_from_str "1RB---_0LC1RF_0RF0RD_0RE1LG_1LA0LE_1LC0RB_0LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_0LF0LD_0LE1RG_1RA0RE_1RC0LB_0RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7041_02 : ~halts (TM_from_str "1RB---_1LC0LC_1LG1RD_0RD0RE_1LF0LG_0LF1RE_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_1RG1LD_0LD0LE_1RF0RG_0RF1LE_1RA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7041_03 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_1LD0RB_0LF0RE_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE1RA_1RD0LB_0RF0LE_0RF1RG_0RA0RG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7041_04 : ~halts (TM_from_str "1RB---_1RC0LD_1LD0LB_1RC1LE_1RF1RC_1RG0RE_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1RD0RB_1LC1RE_1LF1LC_1LG0LE_1LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7041_05 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0LD_0LE0RE_0RF1LF_0LG1RB_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0LD0RD_0RE0LE_0LF1RF_0RG1LB_1RE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_7041_06 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RA_0LF0LE_1RA1LF_0LG0RB_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD1LA_0RF0RE_1LA1RF_0RG0LB_0LA0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7041_07 : ~halts (TM_from_str "1RB---_1RC0RB_1RD0LE_1LC1LE_1LA1LF_0LG1LA_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1LD0RE_1RC1RE_1RA1RF_0RG1RA_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7041_08 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LD_1RF0LE_0RC0LC_1RE1RG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RD_1LF0RE_0LC0RC_1LE1LG_0LA0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7041_09 : ~halts (TM_from_str "1RB---_1RC1LB_1LD1RG_0LD0LE_1RD1LF_1LA0LF_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1RD1LG_0RD0RE_1LD1RF_1RA0RF_1RG0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7041_10 : ~halts (TM_from_str "1RB---_1RC1LF_1RD0LB_1LE1LG_0LA1LE_1LF0LE_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1LD0RB_1RE1RG_0RA1RE_1RF0RE_1LC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7041_11 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0LE_0RE1LC_1LB0RA_0RG0LD_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0RD0RE_0LE1RC_1RB0LA_0LG0RD_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7041_12 : ~halts (TM_from_str "1RB0LA_0RC1RF_0RD1LA_1LD1RE_1LC0LF_---1RG_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_0LD1RA_1RD1LE_1RC0RF_---1LG_1LC1LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7041_13 : ~halts (TM_from_str "1RB0LA_1LB0LC_0LD1LA_0LE---_1RF---_0RF1RG_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_0RD1RA_0RE---_1LF---_0LF1LG_1RC0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7041_14 : ~halts (TM_from_str "1RB0LA_1LC0LD_0RB0LC_0LE1LA_1RF---_0RF1RG_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_0LB0RC_0RE1RA_1LF---_0LF1LG_1RD0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7041_15 : ~halts (TM_from_str "1RB0LA_1LC0LD_1LD0LC_1RE0LG_1RF0LE_0RF1RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_1RD0RC_1LE0RG_1LF0RE_0LF1LC_1RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7041_16 : ~halts (TM_from_str "1RB0LA_1LC0LE_1RD0RD_0LF1LE_0LD1LA_1RG---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1LD0LD_0RF1RE_0RD1RA_1LG---_0LG0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7041_17 : ~halts (TM_from_str "1RB0LA_1LC0LF_---0LD_0LE0RG_1LF0LC_1RD1LA_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_---0RD_0RE0LG_1RF0RC_1LD1RA_0LG1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7041_18 : ~halts (TM_from_str "1RB0LA_1LC0LF_0RE0LD_1RD1LE_1LG0RB_1RC1LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_0LE0RD_1LD1RE_1RG0LB_1LC1RA_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7041_19 : ~halts (TM_from_str "1RB0LA_1LC0LF_0RE1LD_1RE---_1RG0RB_1RE1LA_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_0LE1RD_1LE---_1LG0LB_1LE1RA_1RB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7041_20 : ~halts (TM_from_str "1RB0LA_1LC0LF_0RE1LD_1RE0LG_1LF0RB_1RC1LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_0LE1RD_1LE0RG_1RF0LB_1LC1RA_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7041_21 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LA1LD_1RE---_0RE0RF_1LE0RB_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RA1RD_1LE---_0LE0LF_1RE0LB_1RD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7041_22 : ~halts (TM_from_str "1RB0LA_1LC1LG_1LA0LD_1RE---_1RF0LC_0LG0RG_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RG_1RA0RD_1LE---_1LF0RC_0RG0LG_1RG0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7041_23 : ~halts (TM_from_str "1RB0LA_1LC1RD_1RE0RB_0RB1RC_1RA1LF_1LG0RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1LE0LB_0LB1LC_1LA1RF_1RG0LE_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7041_24 : ~halts (TM_from_str "1RB0LC_0LC1RF_0LD1RC_1RE1LB_0RF0LA_0RA1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LF_0RD1LC_1LE1RB_0LF0RA_0LA1LG_1RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
