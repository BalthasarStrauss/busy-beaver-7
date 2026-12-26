(* CTL7D_2276.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2276) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2276_00 : ~halts (TM_from_str "1RB---_1RC0RG_1LD1RA_1LB0LE_1LB1LF_1RF0LD_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD1LA_1RB0RE_1RB1RF_1LF0RD_1LD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2276_01 : ~halts (TM_from_str "1RB---_1RC0RG_1RD1RE_1LE1RB_1LF0LE_1LC1LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD1LE_1RE1LB_1RF0RE_1RC1RF_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2276_02 : ~halts (TM_from_str "1RB---_1RC1LB_0RD0RF_1LE0RB_0LB1LG_0LA0LD_0LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_0LD0LF_1RE0LB_0RB1RG_0RA0RD_0RF1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2276_03 : ~halts (TM_from_str "1RB---_1RC1LD_1LD0LE_1RF0LC_0LC0LC_0RC0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RD_1RD0RE_1LF0RC_0RC0RC_0LC0LG_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2276_04 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0RG_1LA1LD_1LB0LF_0RE0LB_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1RD0LG_1RA1RD_1RB0RF_0LE0RB_0LA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2276_05 : ~halts (TM_from_str "1RB---_1RC1LF_1LD1RG_0LF0LE_1LD0LD_1RF0RB_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_1RD1LG_0RF0RE_1RD0RD_1LF0LB_0LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2276_06 : ~halts (TM_from_str "1RB---_1RC1RA_0RD1RG_1LE1RA_0LF0LE_1RC0LD_0RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_0LD1LG_1RE1LA_0RF0RE_1LC0RD_0LF0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2276_07 : ~halts (TM_from_str "1RB---_1RC1RC_1LD0LD_1RF0LE_1LD1LB_0RE0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LC_1RD0RD_1LF0RE_1RD1RB_0LE0LG_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2276_08 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LB_1RF0LC_0LD0LD_0RC0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RB_1LF0RC_0RD0RD_0LC0LG_1LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2276_09 : ~halts (TM_from_str "1RB---_1RC1RE_1RD0RB_1LB0LG_1RA1LF_1LG1LC_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1LD0LB_1RB0RG_1LA1RF_1RG1RC_1LE0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2276_10 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0RA_1LE0LD_0LF1LB_1RG1LD_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD0LA_1RE0RD_0RF1RB_1LG1RD_1LE0LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2276_11 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0LD_0RE0LC_1LB1LF_1RG0RA_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0RD_0LE0RC_1RB1RF_1LG0LA_0LC0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2276_12 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RC_0LF1LE_1LB0LA_0RB0LD_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LC_0RF1RE_1RB0RA_0LB0RD_0RD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2276_13 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1RG_1RF0LE_1RD0LD_0RC1LE_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD1LG_1LF0RE_1LD0RD_0LC1RE_1RE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2276_14 : ~halts (TM_from_str "1RB0LA_0RC---_1RD0RE_1LE1RC_0RG0LF_0LG1RF_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_1LD0LE_1RE1LC_0LG0RF_0RG1LF_1LA1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2276_15 : ~halts (TM_from_str "1RB0LA_0RC0LD_1LD1RE_1LA1RA_0LG0RF_1LA1RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RD_1RD1LE_1RA1LA_0RG0LF_1RA1LG_---0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2276_16 : ~halts (TM_from_str "1RB0LA_0RC0LD_1RD---_1LE1RF_0LA0RB_0RD1RG_1RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RD_1LD---_1RE1LF_0RA0LB_0LD1LG_1LG1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2276_17 : ~halts (TM_from_str "1RB0LA_1LC0RD_0LC1LA_0RB1RE_1RB0LF_1RA1LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_0RC1RA_0LB1LE_1LB0RF_1LA1RG_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2276_18 : ~halts (TM_from_str "1RB0LA_1LC1RB_0RE1RD_1LG0RC_1LF---_0LG1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LB_0LE1LD_1RG0LC_1RF---_0RG1RG_1RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2276_19 : ~halts (TM_from_str "1RB0LA_1LC1RC_1RE0LD_1LC0LC_0RA1RF_0RG---_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LC_1LE0RD_1RC0RC_0LA1LF_0LG---_1LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2276_20 : ~halts (TM_from_str "1RB0LA_1LC1RD_0LA0LD_1RE0LC_0RB1RF_1RG---_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_0RA0RD_1LE0RC_0LB1LF_1LG---_1LG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2276_21 : ~halts (TM_from_str "1RB0LA_1LC1RE_1RE0LD_0LB0LG_1LA0RF_0RC0RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_1LE0RD_0RB0RG_1RA0LF_0LC0LD_0LF---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2276_22 : ~halts (TM_from_str "1RB0LA_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RG1LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LG1RA_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2276_23 : ~halts (TM_from_str "1RB0LA_1RC---_1RD1RG_1LE0RB_1RF0LF_0LG1LE_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1LD1LG_1RE0LB_1LF0RF_0RG1RE_0LA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2276_24 : ~halts (TM_from_str "1RB0LA_1RC0LA_1RD1LE_0RE1RF_0LF0RB_1LB1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RA_1LD1RE_0LE1LF_0RF0LB_1RB1LG_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
