(* CTL7D_4425.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4425) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4425_00 : ~halts (TM_from_str "1RB---_0LC1RG_0LD1LC_1LE0LE_1RF0LD_1RA0RE_0LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_0RD1RC_1RE0RE_1LF0RD_1LA0LE_0RF1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4425_01 : ~halts (TM_from_str "1RB---_0LC1RG_0LD1LC_1LE0LE_1RF0LD_1RA0RE_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_0RD1RC_1RE0RE_1LF0RD_1LA0LE_0LD1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4425_02 : ~halts (TM_from_str "1RB---_0RC0RB_0LD1RG_1LD1RE_0LA1LF_1LE0LF_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0RD1LG_1RD1LE_0RA1RF_1RE0RF_0LB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4425_03 : ~halts (TM_from_str "1RB---_0RC1RC_1LD0LD_0RE0RB_1LA1LF_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LC_1RD0RD_0LE0LB_1RA1RF_0RF1RG_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4425_04 : ~halts (TM_from_str "1RB---_1LB1RC_0RC1RD_1LE0RC_0LE0LF_1RE1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_0LC1LD_1RE0LC_0RE0RF_1LE1RG_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4425_05 : ~halts (TM_from_str "1RB---_1LB1RC_1LE1RD_0LB0RC_0RD0LF_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB1LC_1RE1LD_0RB0LC_0LD0RF_0RF1RG_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4425_06 : ~halts (TM_from_str "1RB---_1RC0RB_1LD0LF_0RE1LE_0LA1RB_0LD1LG_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RD0RF_0LE1RE_0RA1LB_0RD1RG_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4425_07 : ~halts (TM_from_str "1RB---_1RC0RE_1LD0LC_1LA0RC_0RE0RF_1LG0LD_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD0RC_1RA0LC_0LE0LF_1RG0RD_0RG1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4425_08 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LC_1LA0RE_0LE1LC_0RF0RG_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RC_1RA0LE_0RE1RC_0LF0LG_1RE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4425_09 : ~halts (TM_from_str "1RB0LA_0LC1LB_1RE1LD_0LC---_0RE0RF_1LG0LB_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1RB_1LE1RD_0RC---_0LE0LF_1RG0RB_0RG1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4425_10 : ~halts (TM_from_str "1RB0LB_0RC0RD_0RD1RF_1LE0LG_1LE0LF_0LG1LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LD_0LD1LF_1RE0RG_1RE0RF_0RG1RA_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4425_11 : ~halts (TM_from_str "1RB0LC_0LC0LD_0RF0LD_1LE1LG_1LC---_0RA1RG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0RD_0LF0RD_1RE1RG_1RC---_0LA1LG_1RG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4425_12 : ~halts (TM_from_str "1RB0LC_0LC0RA_1LA1LD_0RE0LA_0RG1RF_1RE---_0LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LA_1RA1RD_0LE0RA_0LG1LF_1LE---_0RB1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4425_13 : ~halts (TM_from_str "1RB0LC_1LA0RA_0LD0RA_1RE1LD_1RF1RG_0RE---_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LA_0RD0LA_1LE1RD_1LF1LG_0LE---_0RA0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4425_14 : ~halts (TM_from_str "1RB0LC_1LC1RD_0RA1LC_0RE1RA_1LE1RF_1LG0LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_0LA1RC_0LE1LA_1RE1LF_1RG0RB_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4425_15 : ~halts (TM_from_str "1RB0LD_0LC1LE_0RE0RD_1LA0LD_1LD0LF_0RF1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1RE_0LE0LD_1RA0RD_1RD0RF_0LF1LG_1LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4425_16 : ~halts (TM_from_str "1RB0LD_0RC1LD_1LA0RG_0LD1LE_1LF0LE_1RG---_1LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RD_1RA0LG_0RD1RE_1RF0RE_1LG---_1RB1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4425_17 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RG_0LD1LE_0LF---_1LA0LE_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LG_0RD1RE_0RF---_1RA0RE_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4425_18 : ~halts (TM_from_str "1RB0LF_0RC0RA_0RD0LG_1LD0LE_1LF---_1LA1LC_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0LD0RG_1RD0RE_1RF---_1RA1RC_1LA0LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4425_19 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD1RA_1LE---_1RG0RA_0RC1LF_0RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_1RD1LA_1RE---_1LG0LA_0LC1RF_0LF1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4425_20 : ~halts (TM_from_str "1RB0LF_1LB1RC_0RC0RD_1LE1RG_0LE1LA_1RD0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RB1LC_0LC0LD_1RE1LG_0RE1RA_1LD0RA_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4425_21 : ~halts (TM_from_str "1RB0LF_1RC1LE_1RD1RG_1LE---_0RC1LA_0LD0LB_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RE_1LD1LG_1RE---_0LC1RA_0RD0RB_1LE1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4425_22 : ~halts (TM_from_str "1RB0LF_1RC1RE_0RD---_1RE1RF_1LA0RG_1LG0LA_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_0LD---_1LE1LF_1RA0LG_1RG0RA_0LG1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4425_23 : ~halts (TM_from_str "1RB0LG_0RC0RE_1LD1RA_1RE---_1RF1LE_0RG1RC_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_1RD1LA_1LE---_1LF1RE_0LG1LC_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4425_24 : ~halts (TM_from_str "1RB0LG_1LC1RF_0RF1LD_1LE0LD_1RB---_1LA0RB_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0LF1RD_1RE0RD_1LB---_1RA0LB_0RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
