(* CTL7D_6646.v — 19 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6646) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6646_00 : ~halts (TM_from_str "1RB1LG_0LC1LB_1LF0RD_1LE0RC_0LC0LA_1RD0LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1RB_1RF0LD_1RE0LC_0RC0RA_1LD0RF_---0LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6646_01 : ~halts (TM_from_str "1RB1LG_0RC1RA_1RD---_1LD0LE_1RF1LE_0RG0LD_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LA_1LD---_1RD0RE_1LF1RE_0LG0RD_1RA0LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6646_02 : ~halts (TM_from_str "1RB1LG_1LB0LC_1LD0RE_1RE0LD_1LF0RC_1RA0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RB0RC_1RD0LE_1LE0RD_1RF0LC_1LA0RA_---0LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6646_03 : ~halts (TM_from_str "1RB1LG_1RC0RA_0LD0LF_0LE1LE_1LA1LC_---0RE_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LA_0RD0RF_0RE1RE_1RA1RC_---0LE_0LF1LB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6646_04 : ~halts (TM_from_str "1RB1LG_1RC0RD_1LD1RE_0LA0LC_0RF---_1RD0RB_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LD_1RD1LE_0RA0RC_0LF---_1LD0LB_0RD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6646_05 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RA1LD_0RE0LE_1LG1LB_0LB1RC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_0LA1RD_0LE0RE_1RG1RB_0RB1LC_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6646_06 : ~halts (TM_from_str "1RB1RB_1LC1RF_0LE0LD_1LB1LG_1LA0RF_0RA1RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LF_0RE0RD_1RB1RG_1RA0LF_0LA1LB_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6646_07 : ~halts (TM_from_str "1RB1RB_1RC0RB_1RD1RG_1LE1RB_1LA0LF_1LE0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LB_1LD1LG_1RE1LB_1RA0RF_1RE0RE_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6646_08 : ~halts (TM_from_str "1RB1RC_1LA0LE_0RF0LD_0LF1LB_1LA1RD_1LB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_0LF0RD_0RF1RB_1RA1LD_1RB0LG_1LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6646_09 : ~halts (TM_from_str "1RB1RC_1LA1LF_0RB1RD_0RE0RG_1RC---_1RA0LD_0LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RF_0LB1LD_0LE0LG_1LC---_1LA0RD_0RG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6646_10 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA0RD_0RE0LE_1LD1LC_1LE0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1LA0LD_0LE0RE_1RD1RC_1RE0LG_1LC---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6646_11 : ~halts (TM_from_str "1RB1RD_0RC0LE_1RD1LF_0RE0LC_1LF0RG_1LA0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RE_1LD1RF_0LE0RC_1RF0LG_1RA0RF_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6646_12 : ~halts (TM_from_str "1RB1RD_1LC1RA_0LE1LD_0RB0LF_---1LC_1LG0RB_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LA_0RE1RD_0LB0RF_---1RC_1RG0LB_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6646_13 : ~halts (TM_from_str "1RB1RD_1RC0LD_1LD0LD_1RF0LE_0LD1LD_1LB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RD_1RD0RD_1LF0RE_0RD1RD_1RB1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6646_14 : ~halts (TM_from_str "1RB1RE_1LC1RC_1RA0LD_1RA1LB_0RE0RF_1RF0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LC_1LA0RD_1LA1RB_0LE0LF_1LF0RG_---1RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6646_15 : ~halts (TM_from_str "1RB1RF_0RC1LG_1RD---_1LE0LD_1RA0LD_0RA0LG_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RG_1LD---_1RE0RD_1LA0RD_0LA0RG_0LC0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6646_16 : ~halts (TM_from_str "1RB1RF_0RC1RA_1LD0LE_1LE0RB_1RD1LC_1RG1RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LA_1RD0RE_1RE0LB_1LD1RC_1LG1LC_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6646_17 : ~halts (TM_from_str "1RB1RG_0LB1RC_0LD0RF_0LE1LD_1RA1LC_0RB1RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB1LC_0RD0LF_0RE1RD_1LA1RC_0LB1LA_---1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6646_18 : ~halts (TM_from_str "1RB1RG_0RC0RE_1LD1RD_0LE0RF_1RA0LD_1LD---_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LE_1RD1LD_0RE0LF_1LA0RD_1RD---_1LB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
