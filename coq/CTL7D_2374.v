(* CTL7D_2374.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2374) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2374_00 : ~halts (TM_from_str "1RB1RG_1LC0LB_---1LD_1LE1LD_1RF0LE_1RA1RG_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_---1RD_1RE1RD_1LF0RE_1LA1LG_0LE0RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2374_01 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RD0LB_1RE0RC_0RF0RB_1RA0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1LD0RB_1LE0LC_0LF0LB_1LA0RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2374_02 : ~halts (TM_from_str "1RB1RG_1LC0LE_0RE0LD_0LC1LF_1RE0RA_0LC0RC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_0LE0RD_0RC1RF_1LE0LA_0RC0LC_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2374_03 : ~halts (TM_from_str "1RB1RG_1LC0LG_1LD1LC_1RE0LB_1LC0RF_---1RA_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RG_1RD1RC_1LE0RB_1RC0LF_---1LA_0LD1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2374_04 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LF0LD_1LE0RD_0LC0RD_1LA---_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RF0RD_1RE0LD_0RC0LD_1RA---_0RB0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2374_05 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LG1LD_1LE0LD_1RF0LB_---1RE_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RG1RD_1RE0RD_1LF0RB_---1LE_1LB1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2374_06 : ~halts (TM_from_str "1RB1RG_1LC0RB_0LD0RD_1RA0RE_0LF0LC_1LD0RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LB_0RD0LD_1LA0LE_0RF0RC_1RD0LB_1LE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2374_07 : ~halts (TM_from_str "1RB1RG_1LC0RC_1LD0LD_1RE0LC_1RF0RD_1RA0RC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_1RD0RD_1LE0RC_1LF0LD_1LA0LC_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2374_08 : ~halts (TM_from_str "1RB1RG_1LC0RC_1LF0LD_0RE1LF_0LC---_1RA1LC_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_1RF0RD_0LE1RF_0RC---_1LA1RC_0LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2374_09 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LB0LD_1LA0LC_1RF---_1LA1RF_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0RB0RD_1RA0RC_1LF---_1RA1LF_0LF1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2374_10 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LD0LB_1RE0LC_1RF1RD_1LD0RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0RD0RB_1LE0RC_1LF1LD_1RD0LA_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2374_11 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LF0LD_1RA0LE_1RD0LC_1RF0RC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1RF0RD_1LA0RE_1LD0RC_1LF0LC_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2374_12 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RD0LD_1RA0LC_1RF1RD_0LE0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LD0RD_1LA0RC_1LF1LD_0RE0RA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2374_13 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RF0LD_1LE0LC_0RF1LC_1LC1RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LF0RD_1RE0RC_0LF1RC_1RC1LA_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2374_14 : ~halts (TM_from_str "1RB1RG_1LC0RF_0RF0LD_1RE1LE_1LD1LB_---1RA_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_0LF0RD_1LE1RE_1RD1RB_---1LA_0LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2374_15 : ~halts (TM_from_str "1RB1RG_1LC1LB_0RD1LA_1RA1RE_1LC1RF_1LD0RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_0LD1RA_1LA1LE_1RC1LF_1RD0LD_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2374_16 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RD0LB_0LE1RE_0RF1RG_---0LG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LD0RB_0RE1LE_0LF1LG_---0RG_0LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2374_17 : ~halts (TM_from_str "1RB1RG_1LC1LF_0LE0RD_1LE1LB_1RA0LD_---0LG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RF_0RE0LD_1RE1RB_1LA0RD_---0RG_1LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2374_18 : ~halts (TM_from_str "1RB1RG_1LC1LF_1RD0LB_1RE1RD_1LB0RA_1RE1LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RF_1LD0RB_1LE1LD_1RB0LA_1LE1RB_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2374_19 : ~halts (TM_from_str "1RB1RG_1LC1LG_1RE1LD_1LB0LD_0RA1RF_---1RE_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_1LE1RD_1RB0RD_0LA1LF_---1LE_1LC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2374_20 : ~halts (TM_from_str "1RB1RG_1LC1RC_0RA1RD_1LE1RD_0LF0LE_0LB1LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LC_0LA1LD_1RE1LD_0RF0RE_0RB1RE_0LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2374_21 : ~halts (TM_from_str "1RB1RG_1LC1RE_1LG1LD_0RB1LF_1LA1RB_0LE0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LE_1RG1RD_0LB1RF_1RA1LB_0RE0RC_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2374_22 : ~halts (TM_from_str "1RB1RG_1LC1RF_0LA1RD_---1LE_0RB1LA_1RC0LA_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_0RA1LD_---1RE_0LB1RA_1LC0RA_0LE0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2374_23 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1LD_1LE1LC_1LF0LD_1RF0RA_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1RD_1RE1RC_1RF0RD_1LF0LA_1RD1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2374_24 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1RF_0LE1LE_1RC0LD_1LD1LG_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1LF_0RE1RE_1LC0RD_1RD1RG_0LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
