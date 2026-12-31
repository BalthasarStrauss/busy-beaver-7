(* CTL7D_6988.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6988) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6988_00 : ~halts (TM_from_str "1RB---_0RC0LD_1RD0RF_1LE1RG_1LF0LE_0LA0RB_1LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RD_1LD0LF_1RE1LG_1RF0RE_0RA0LB_1RD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6988_01 : ~halts (TM_from_str "1RB---_0RC1RG_0RD1LC_1RE1RB_1LF0LE_1RF1LD_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_0LD1RC_1LE1LB_1RF0RE_1LF1RD_0LA0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6988_02 : ~halts (TM_from_str "1RB---_1LC0LE_1RD1LB_0RE1RD_1LB1LF_0RF1RG_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RE_1LD1RB_0LE1LD_1RB1RF_0LF1LG_1LB0LA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6988_03 : ~halts (TM_from_str "1RB---_1LC0LG_1LD1LC_1RE0LF_1RA0LF_0LB0RA_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RG_1RD1RC_1LE0RF_1LA0RF_0RB0LA_0RC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6988_04 : ~halts (TM_from_str "1RB---_1LC1LG_1LA1RD_0RD0RE_1LF0LC_0RB0LF_0LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RG_1RA1LD_0LD0LE_1RF0RC_0LB0RF_0RG1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6988_05 : ~halts (TM_from_str "1RB---_1LC1RE_0RE0RD_1LA0LD_1LF0RB_0LF0LG_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0LE0LD_1RA0RD_1RF0LB_0RF0RG_1LF1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6988_06 : ~halts (TM_from_str "1RB---_1LC1RG_0LD0LB_1LE0LB_1RF0RC_1RD0RA_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RD0RB_1RE0RB_1LF0LC_1LD0LA_0LF1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6988_07 : ~halts (TM_from_str "1RB---_1RC0LG_1LD0LF_1LF1RE_1LE0RD_0LF1LB_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1RD0RF_1RF1LE_1RE0LD_0RF1RB_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6988_08 : ~halts (TM_from_str "1RB---_1RC1RB_0LD1RE_0RA0LC_1LD0RF_0RG0RB_0RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_0RD1LE_0LA0RC_1RD0LF_0LG0LB_0LD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6988_09 : ~halts (TM_from_str "1RB---_1RC1RC_1LD0LG_1LE1LD_1RF0LC_0LG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LC_1RD0RG_1RE1RD_1LF0RC_0RG1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6988_10 : ~halts (TM_from_str "1RB0LA_0RC0LC_0LD1RE_1LA1RD_1RF---_1LD0RG_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RC_0RD1LE_1RA1LD_1LF---_1RD0LG_0LF1LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6988_11 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA1RF_0RF---_0RD0LG_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LD_0RD1LE_1RA1LF_0LF---_0LD0RG_0LE0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6988_12 : ~halts (TM_from_str "1RB0LA_1LC0LE_1LD0LC_0RB1LG_1RF1LA_0RF1RC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1RD0RC_0LB1RG_1LF1RA_0LF1LC_0LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6988_13 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LB0LD_1RE0RG_1RF---_0LC1RC_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RB0RD_1LE0LG_1LF---_0RC1LC_0LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6988_14 : ~halts (TM_from_str "1RB0LA_1LC0LG_1RE0LD_0LC---_0RE1RF_1LG0RF_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1LE0RD_0RC---_0LE1LF_1RG0LF_0LC1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6988_15 : ~halts (TM_from_str "1RB0LA_1LC1LD_1LA0LD_1RE0RG_0RE1RF_1LG0LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RD_1RA0RD_1LE0LG_0LE1LF_1RG0RC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6988_16 : ~halts (TM_from_str "1RB0LA_1RC0LD_1LB0LG_1RG0LE_1RF---_0RF1RC_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RD_1RB0RG_1LG0RE_1LF---_0LF1LC_1RA1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6988_17 : ~halts (TM_from_str "1RB0LB_1LC1LE_0LG0LD_1RE1RC_1LF0RD_0RG1LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RE_0RG0RD_1LE1LC_1RF0LD_0LG1RA_---1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6988_18 : ~halts (TM_from_str "1RB0LB_1LC1RC_0LG1RD_---0RE_0RF1RA_1LC1RF_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LC_0RG1LD_---0LE_0LF1LA_1RC1LF_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6988_19 : ~halts (TM_from_str "1RB0LB_1LC1RC_0RG0RD_1LC1LE_1RD1LF_1LC0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LC_0LG0LD_1RC1RE_1LD1RF_1RC0RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6988_20 : ~halts (TM_from_str "1RB0LC_0RC0LC_0LD0RD_1LE0LG_0RF1LC_1RA0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RC_0RD0LD_1RE0RG_0LF1RC_1LA0RE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6988_21 : ~halts (TM_from_str "1RB0LC_0RC0LC_0LD0RE_1LE1LG_1RA0LF_1LC1RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0RC_0RD0LE_1RE1RG_1LA0RF_1RC1LF_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6988_22 : ~halts (TM_from_str "1RB0LC_1LA0LD_0LD---_1RE1LG_0RE1RF_1LD0LA_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RD_0RD---_1LE1RG_0LE1LF_1RD0RA_1LB0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6988_23 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD0LF_0RB---_1RA1RC_0RA0LG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD0RF_0LB---_1LA1LC_0LA0RG_0LC0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6988_24 : ~halts (TM_from_str "1RB0LC_1RC---_1LD0RF_0LE0LA_1RF0LB_0RG0LG_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD0LF_0RE0RA_1LF0RB_0LG0RG_1RG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
