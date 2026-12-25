(* CTL7D_185.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 185) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_185_00 : ~halts (TM_from_str "1RB---_0RC1LC_0RD0LF_1LD0LE_1RA0LG_1RB1LF_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_0LD0RF_1RD0RE_1LA0RG_1LB1RF_1RE0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_185_01 : ~halts (TM_from_str "1RB---_0RC1LC_1LD0RG_0LE0LF_1RA0LF_0LC0RB_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1RD0LG_0RE0RF_1LA0RF_0RC0LB_1LB0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_185_02 : ~halts (TM_from_str "1RB---_0RC1LC_1RD1RE_1LB0LD_0RF0RG_1RB1RA_1RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1LD1LE_1RB0RD_0LF0LG_1LB1LA_1LF0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_185_03 : ~halts (TM_from_str "1RB---_0RC1LC_1RD1RE_1LB0LD_1RF1RG_0LF0RA_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_1LD1LE_1RB0RD_1LF1LG_0RF0LA_0LB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_185_04 : ~halts (TM_from_str "1RB---_0RC1LD_1LA1RG_1LB1LE_1RF0LB_---0RD_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RD_1RA1LG_1RB1RE_1LF0RB_---0LD_1LB1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_185_05 : ~halts (TM_from_str "1RB---_0RC1LD_1LD0LA_1RE0LG_1LB0RF_1LA0RD_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RD_1RD0RA_1LE0RG_1RB0LF_1RA0LD_1RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_185_06 : ~halts (TM_from_str "1RB---_0RC1LD_1LD0RA_1LE0LF_1RE0RD_1LG0LD_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RD_1RD0LA_1RE0RF_1LE0LD_1RG0RD_1LD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_185_07 : ~halts (TM_from_str "1RB---_0RC1LE_0RD0RG_1RE1LF_1LD0RF_0LG0LF_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_0LD0LG_1LE1RF_1RD0LF_0RG0RF_1LA1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_185_08 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1LF_0LE1RF_1RB0LB_1RC1RG_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1RD1RF_0RE1LF_1LB0RB_1LC1LG_0LA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_185_09 : ~halts (TM_from_str "1RB---_0RC1LE_1RD1RG_1LE0LB_1RC1RF_1LB0LF_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1LD1LG_1RE0RB_1LC1LF_1RB0RF_0LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_185_10 : ~halts (TM_from_str "1RB---_0RC1LF_1LD1RA_0LE0LC_1RF0LF_0RG0LE_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1RD1LA_0RE0RC_1LF0RF_0LG0RE_0RC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_185_11 : ~halts (TM_from_str "1RB---_0RC1LF_1RD0LA_1LE0RB_0LB0LF_0RG0LG_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1LD0RA_1RE0LB_0RB0RF_0LG0RG_1RE0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_185_12 : ~halts (TM_from_str "1RB---_0RC1LF_1RD0LD_0RE1LG_1LA0RF_0LC1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1LD0RD_0LE1RG_1RA0LF_0RC1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_185_13 : ~halts (TM_from_str "1RB---_0RC1LF_1RD0LG_0RE0RF_1LC1LE_1LA0LE_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1LD0RG_0LE0LF_1RC1RE_1RA0RE_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_185_14 : ~halts (TM_from_str "1RB---_0RC1LF_1RD1RA_1RE0RC_1LB0LE_1RE0LG_1LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1LD1LA_1LE0LC_1RB0RE_1LE0RG_1RF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_185_15 : ~halts (TM_from_str "1RB---_0RC1LG_0RD1RE_0LE0LD_1RF0RC_1LB0LD_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_0LD1LE_0RE0RD_1LF0LC_1RB0RD_1RF0RA") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_185_16 : ~halts (TM_from_str "1RB---_0RC1LG_0RD1RG_1RE0LA_1LF0LG_0LG1LF_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_0LD1LG_1LE0RA_1RF0RG_0RG1RF_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_185_17 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0LE_1LE0LC_0LF1LE_0RA0LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1RD0RE_1RE0RC_0RF1RE_0LA0RD_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_185_18 : ~halts (TM_from_str "1RB---_0RC1LG_1LD0RG_0LE0LC_0RG1LF_1LE1LB_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1RD0LG_0RE0RC_0LG1RF_1RE1RB_0RA1LC") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_185_19 : ~halts (TM_from_str "1RB---_0RC1LG_1RD0LF_1RE0LG_1LF0RA_0LG0LB_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1LD0RF_1LE0RG_1RF0LA_0RG0RB_1LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_185_20 : ~halts (TM_from_str "1RB---_0RC1LG_1RD0RD_1RE0RG_1RF1LB_0LB0RA_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1LD0LD_1LE0LG_1LF1RB_0RB0LA_0RF0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_185_21 : ~halts (TM_from_str "1RB---_0RC1LG_1RD1RE_1LE0LB_0RA1RF_1LB0LF_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RG_1LD1LE_1RE0RB_0LA1LF_1RB0RF_1LC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_185_22 : ~halts (TM_from_str "1RB---_0RC1RA_0LD0LG_0RE0RG_1RF0LC_1RG0LB_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_0RD0RG_0LE0LG_1LF0RC_1LG0RB_1RE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_185_23 : ~halts (TM_from_str "1RB---_0RC1RA_0LD0LG_0RE1RA_1RF0LC_1RG0LD_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_0RD0RG_0LE1LA_1LF0RC_1LG0RD_1RE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_185_24 : ~halts (TM_from_str "1RB---_0RC1RA_1LD0LF_0RD1RE_1RF0LB_1LG1LC_0RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LA_1RD0RF_0LD1LE_1LF0RB_1RG1RC_0LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
