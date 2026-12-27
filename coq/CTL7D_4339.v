(* CTL7D_4339.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4339) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4339_00 : ~halts (TM_from_str "1RB---_1LC0RG_0RD1LB_0LF0LE_1LD0LD_1RF0RA_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0LD1RB_0RF0RE_1RD0RD_1LF0LA_1RB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4339_01 : ~halts (TM_from_str "1RB---_1LC0RG_0RF0LD_1LE0LF_0LC0RC_1LB1LA_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0LF0RD_1RE0RF_0RC0LC_1RB1RA_1LB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4339_02 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LB_1RE1LA_0RC1LF_1LB1RF_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RB_1LE1RA_0LC1RF_1RB1LF_0LE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4339_03 : ~halts (TM_from_str "1RB---_1LC1LE_1LD0LB_1LA1LC_0RF1RF_1LB0RG_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RE_1RD0RB_1RA1RC_0LF1LF_1RB0LG_1RB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4339_04 : ~halts (TM_from_str "1RB---_1LC1RC_1RE0LD_1LA0LG_1RA0RF_1LG0RD_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_1LE0RD_1RA0RG_1LA0LF_1RG0LD_1RD1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4339_05 : ~halts (TM_from_str "1RB---_1LC1RD_1LE0RB_0RB1RG_0LF0LC_0LA1LB_0RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_1RE0LB_0LB1LG_0RF0RC_0RA1RB_0LF1LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4339_06 : ~halts (TM_from_str "1RB---_1LC1RE_1LD0LC_1RE0LG_0LG1RF_1RE0RA_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RD0RC_1LE0RG_0RG1LF_1LE0LA_1LB0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4339_07 : ~halts (TM_from_str "1RB---_1LC1RE_1RD0LC_1LB0LG_0LF0RF_0RD1RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LD0RC_1RB0RG_0RF0LF_0LD1LG_1LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4339_08 : ~halts (TM_from_str "1RB---_1LC1RE_1RD0LD_1RA0LF_1RB0RC_1LG0LF_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LD0RD_1LA0RF_1LB0LC_1RG0RF_0RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4339_09 : ~halts (TM_from_str "1RB---_1LC1RF_1RD0LC_1LE0RB_0LB0LE_1LF1RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LD0RC_1RE0LB_0RB0RE_1RF1LG_0LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4339_10 : ~halts (TM_from_str "1RB---_1LC1RF_1RE1LD_1LB0RF_1LG0RC_0LE1RB_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_1LE1RD_1RB0LF_1RG0LC_0RE1LB_0RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4339_11 : ~halts (TM_from_str "1RB---_1LC1RG_1LD0LC_1LE1LD_1RF0RF_1LE1RG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1RD0RC_1RE1RD_1LF0LF_1RE1LG_1LA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4339_12 : ~halts (TM_from_str "1RB---_1RC0LD_0LB1LC_1RE0RC_0RF0RA_0RG1RD_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_0RB1RC_1LE0LC_0LF0LA_0LG1LD_1RB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4339_13 : ~halts (TM_from_str "1RB---_1RC0RA_1LD0RD_0RG0LE_1RB0LF_1LE0LE_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_1RD0LD_0LG0RE_1LB0RF_1RE0RE_0RE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4339_14 : ~halts (TM_from_str "1RB---_1RC0RE_1RD0RB_1LE0LF_1RC0LF_1LB1LG_0LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1LD0LB_1RE0RF_1LC0RF_1RB1RG_0RF1RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4339_15 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0RB_1LD0LE_1LB1LF_0LE1LA_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD0LB_1RD0RE_1RB1RF_0RE1RA_1LC0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4339_16 : ~halts (TM_from_str "1RB---_1RC1LG_1RD0RG_1LE0RF_1LC0LE_1RB0RA_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1LD0LG_1RE0LF_1RC0RE_1LB0LA_0LE0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4339_17 : ~halts (TM_from_str "1RB---_1RC1RA_0LD1RD_0RA0LE_0LD1LF_0LG0RC_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_0RD1LD_0LA0RE_0RD1RF_0RG0LC_1RE0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4339_18 : ~halts (TM_from_str "1RB---_1RC1RD_1RD0LF_1RE0RC_1LF0RG_1LC0LC_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1LD0RF_1LE0LC_1RF0LG_1RC0RC_1LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4339_19 : ~halts (TM_from_str "1RB0LA_0LC0LD_1LA1LB_0RA1RE_1RF---_0RD1RG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0RD_1RA1RB_0LA1LE_1LF---_0LD1LG_1LC0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4339_20 : ~halts (TM_from_str "1RB0LA_0LC0RE_1LD1LD_1LA0LG_0RC0RF_1RE0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LE_1RD1RD_1RA0RG_0LC0LF_1LE0LD_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4339_21 : ~halts (TM_from_str "1RB0LA_0LC1LF_1RD0LC_0RE1RG_1RF0RC_1LB0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1RF_1LD0RC_0LE1LG_1LF0LC_1RB0RA_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4339_22 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD0RD_1LE1RF_1LD0LA_---0RB_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LG_0RD0LD_1RE1LF_1RD0RA_---0LB_1LB0LF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4339_23 : ~halts (TM_from_str "1RB0LA_1LC1RB_0RE1RD_1LF0RC_1LD---_1LA1LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LB_0LE1LD_1RF0LC_1RD---_1RA1RG_0RF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4339_24 : ~halts (TM_from_str "1RB0LA_1RC0RG_1LD1RF_0LA0LE_1LD1RE_0LB0RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1RD1LF_0RA0RE_1RD1LE_0RB0LD_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
