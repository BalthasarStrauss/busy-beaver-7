(* CTL7D_4950.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4950) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4950_00 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RF1LD_1LE1LA_1LC---_1LA1LF_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_1LF1RD_1RE1RA_1RC---_1RA1RF_0LA1LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4950_01 : ~halts (TM_from_str "1RB0LB_1LC1LG_1LE1LD_1LE0LA_1RF0RE_1LA1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RG_1RE1RD_1RE0RA_1LF0LE_1RA1LE_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4950_02 : ~halts (TM_from_str "1RB0LB_1LC1LG_1RD0LC_1RD0RE_1LF1RE_0RE1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RG_1LD0RC_1LD0LE_1RF1LE_0LE1RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4950_03 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RA1LD_0RA0LF_0RC0LA_1LD1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1LA1RD_0LA0RF_0LC0RA_1RD1RG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4950_04 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LE1LD_1LE1LC_1RA0LG_0RG0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_0RE1RD_1RE1RC_1LA0RG_0LG0LA_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4950_05 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RD1LB_0RG1RE_1RC0RF_---0LB_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_1LD1RB_0LG1LE_1LC0LF_---0RB_0LA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4950_06 : ~halts (TM_from_str "1RB0LB_1RC0LB_0RD---_1RE1LE_0LF0RG_1LA1RF_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RB_0LD---_1LE1RE_0RF0LG_1RA1LF_0LB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4950_07 : ~halts (TM_from_str "1RB0LB_1RC0LF_1RD0RA_0RE1RG_1LE0LA_1RE0RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RF_1LD0LA_0LE1LG_1RE0RA_1LE0LD_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4950_08 : ~halts (TM_from_str "1RB0LB_1RC1LA_1LD1RE_1LA0LA_0RD0RF_0RG---_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_1RD1LE_1RA0RA_0LD0LF_0LG---_0LA0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4950_09 : ~halts (TM_from_str "1RB0LB_1RC1LA_1LD1RE_1LA0LA_0RD0RF_0RG---_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_1RD1LE_1RA0RA_0LD0LF_0LG---_0LA1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4950_10 : ~halts (TM_from_str "1RB0LC_0LA1LB_1RD0RB_0RE0RG_0RF1RC_1LA1RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1RB_1LD0LB_0LE0LG_0LF1LC_1RA1LF_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4950_11 : ~halts (TM_from_str "1RB0LC_0LA1RD_1LA0RD_1LB1RE_0RD0RF_0RA1RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA1LD_1RA0LD_1RB1LE_0LD0LF_0LA1LG_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4950_12 : ~halts (TM_from_str "1RB0LC_0LB1RC_0RD1LD_1LE0RF_1LA1LG_1LB1RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RB1LC_0LD1RD_1RE0LF_1RA1RG_1RB1LD_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4950_13 : ~halts (TM_from_str "1RB0LC_0LC0RD_1LF1LA_0RE0RF_1RA0RG_0LE1LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LD_1RF1RA_0LE0LF_1LA0LG_0RE1RF_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4950_14 : ~halts (TM_from_str "1RB0LC_0LC0RE_0LD1LD_1LA1LD_1RG1RF_1LC0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LE_0RD1RD_1RA1RD_1LG1LF_1RC0LA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4950_15 : ~halts (TM_from_str "1RB0LC_0LC0RE_0LD1LD_1LA1RA_1RG1RF_1LC0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LE_0RD1RD_1RA1LA_1LG1LF_1RC0LA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4950_16 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1RE_0LE1LC_0LF0LE_1RG0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD1LE_0RE1RC_0RF0RE_1LG0LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4950_17 : ~halts (TM_from_str "1RB0LC_0RC0RD_1LD1LC_1LE1RF_1LA1LF_1LE0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LD_1RD1RC_1RE1LF_1RA1RF_1RE0RG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4950_18 : ~halts (TM_from_str "1RB0LC_0RC1LA_1RD0LD_0RE0RD_1LA1RF_0LG0LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RA_1LD0RD_0LE0LD_1RA1LF_0RG0RF_---0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4950_19 : ~halts (TM_from_str "1RB0LC_0RC1RB_1RD0RE_1LE0RC_0RG0LF_1LA0LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1LD0LE_1RE0LC_0LG0RF_1RA0RF_---0RA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4950_20 : ~halts (TM_from_str "1RB0LC_0RC1RB_1RD0RF_1LE0LB_1LA0LE_1RD1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1LD0LF_1RE0RB_1RA0RE_1LD1LG_0RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4950_21 : ~halts (TM_from_str "1RB0LC_0RC1RB_1RD0RF_1LE0RC_1LA0LE_1RG0LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1LD0LF_1RE0LC_1RA0RE_1LG0RE_---0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4950_22 : ~halts (TM_from_str "1RB0LC_1LA---_0RC1RD_0RE1RA_1LF1LC_0LG0LF_1RG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_0LC1LD_0LE1LA_1RF1RC_0RG0RF_1LG0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4950_23 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LA_0RE0LA_1RF1RD_1LD1RG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RA_0LE0RA_1LF1LD_1RD1LG_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4950_24 : ~halts (TM_from_str "1RB0LC_1LA0RC_0RD1LE_1LE0RG_0LF---_1LG0RF_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LC_0LD1RE_1RE0LG_0RF---_1RG0LF_0RB0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
