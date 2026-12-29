(* CTL7D_6579.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6579) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6579_00 : ~halts (TM_from_str "1RB---_0LC1RF_1LD1LB_0RE0LB_0RG0RA_0RB0RD_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_1RD1RB_0LE0RB_0LG0LA_0LB0LD_1RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6579_01 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0LG_0LE1RE_0RA0LF_1LD0LC_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_1RD0RG_0RE1LE_0LA0RF_1RD0RC_1LA0LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6579_02 : ~halts (TM_from_str "1RB---_0RC1RG_1RD0RA_1LE0LE_1RF0LD_1RD0LC_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LG_1LD0LA_1RE0RE_1LF0RD_1LD0RC_1LE1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6579_03 : ~halts (TM_from_str "1RB---_1LC0RE_0LD0LB_1LA0LB_1LF1LC_1RG0RA_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD0RB_1RA0RB_1RF1RC_1LG0LA_0RE0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6579_04 : ~halts (TM_from_str "1RB---_1RC0RC_0LD0LG_0RF0RE_1LD1RA_1RG0LG_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_0RD0RG_0LF0LE_1RD1LA_1LG0RG_1RF1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6579_05 : ~halts (TM_from_str "1RB0LA_0LC0RF_0RD1LC_1RG1RE_1RA1LE_0RD0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LF_0LD1RC_1LG1LE_1LA1RE_0LD0LA_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6579_06 : ~halts (TM_from_str "1RB0LA_0RC1RC_1LD1RF_0RE1LE_0LG1LF_1LA0RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LC_1RD1LF_0LE1RE_0RG1RF_1RA0LB_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6579_07 : ~halts (TM_from_str "1RB0LB_0LC0RG_0RD1LC_1RE0LE_0LF---_0RD1RA_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_0LD1RC_1LE0RE_0RF---_0LD1LA_1LF1RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6579_08 : ~halts (TM_from_str "1RB0LB_0RC0RF_1LD0RG_1LE0RC_1RA0LC_1RE0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LF_1RD0LG_1RE0LC_1LA0RC_1LE0RD_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6579_09 : ~halts (TM_from_str "1RB0LB_1RC0LE_1LD0RB_1LF1LA_0RF1LD_1LB1LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RE_1RD0LB_1RF1RA_0LF1RD_1RB1RG_---1LE") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6579_10 : ~halts (TM_from_str "1RB0LC_1LA0LA_1RD1LA_1RE1LA_1RB0RF_1RG---_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RA_1LD1RA_1LE1RA_1LB0LF_1LG---_1LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6579_11 : ~halts (TM_from_str "1RB0LC_1LC---_0RE1LD_0LC1LD_0RF1RE_1RA1RG_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_0LE1RD_0RC1RD_0LF1LE_1LA1LG_1RE0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6579_12 : ~halts (TM_from_str "1RB0LC_1LC---_0RE1LD_0LC1LD_0RF1RE_1RA1RG_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_0LE1RD_0RC1RD_0LF1LE_1LA1LG_1LE0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6579_13 : ~halts (TM_from_str "1RB0LC_1LC---_1RF0LD_0RE0LF_1LB1RG_0RB0RE_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_1LF0RD_0LE0RF_1RB1LG_0LB0LE_1LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6579_14 : ~halts (TM_from_str "1RB0LC_1LC---_1RF0LD_0RE0LF_1LB1RG_1RD0RE_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_1LF0RD_0LE0RF_1RB1LG_1LD0LE_1LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6579_15 : ~halts (TM_from_str "1RB0LD_1LC---_0LD1LC_0RE1LC_0RF1RE_1RA1RG_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_0RD1RC_0LE1RC_0LF1LE_1LA1LG_1RE0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6579_16 : ~halts (TM_from_str "1RB0LD_1LC0LE_0RA1LB_1RE0LF_1LF1LB_---1RG_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RE_0LA1RB_1LE0RF_1RF1RB_---1LG_0LC1LA") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6579_17 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0LF_1LA1LB_0LF---_1LG0RA_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0RF_1RA1RB_0RF---_1RG0LA_0RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6579_18 : ~halts (TM_from_str "1RB0LF_1LC1RB_0RE0RD_1LA1RC_1RF0RG_1LA1RF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_0LE0LD_1RA1LC_1LF0LG_1RA1LF_0LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6579_19 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RG0LD_1LA0RG_1LF1LD_---0LB_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1LG0RD_1RA0LG_1RF1RD_---0RB_0RC0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6579_20 : ~halts (TM_from_str "1RB0LF_1RC0RE_0RD0RA_1LE1RF_0LA1LF_0LA0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_0LD0LA_1RE1LF_0RA1RF_0RA0LG_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6579_21 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD1RG_---0LE_1RA1LE_1LG1LA_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD1LG_---0RE_1LA1RE_1RG1RA_0LD1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6579_22 : ~halts (TM_from_str "1RB0LF_1RC0RG_0LD---_1LA0RE_1RD1RA_1LA1LF_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_0RD---_1RA0LE_1LD1LA_1RA1RF_0LE0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6579_23 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RE0LD_1LA0LD_1LF0RB_0LB1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1LE0RD_1RA0RD_1RF0LB_0RB1RF_---0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6579_24 : ~halts (TM_from_str "1RB0LG_1RC0RA_0LD0RE_1LB1LD_1RF0RD_0RB---_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0RD0LE_1RB1RD_1LF0LD_0LB---_0RA1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
