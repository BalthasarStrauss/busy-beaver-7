(* CTL7D_648.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 648) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_648_00 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RF1LD_1RD1LA_1LD0LB_0LD1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1LF1RD_1LD1RA_1RD0RB_0RD1LG_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_648_01 : ~halts (TM_from_str "1RB0RE_1LC0RA_1RG1LD_1RA1LG_1RF1LE_---0RC_0LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1LG1RD_1LA1RG_1LF1RE_---0LC_0RD1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_648_02 : ~halts (TM_from_str "1RB0RE_1LC0RB_0LE1LD_0RA1LG_0LF1LB_1RD1LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LB_0RE1RD_0LA1RG_0RF1RB_1LD1RE_1RF---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_648_03 : ~halts (TM_from_str "1RB0RE_1LC0RB_1RA0LD_0RE0LB_1RF1LF_1RG0LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LB_1LA0RD_0LE0RB_1LF1RF_1LG0RG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_648_04 : ~halts (TM_from_str "1RB0RE_1LC0RB_1RG0LD_1LE0LE_1LF0LC_1RA---_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LB_1LG0RD_1RE0RE_1RF0RC_1LA---_1LB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_648_05 : ~halts (TM_from_str "1RB0RE_1LC0RC_---1LD_1LE0LD_0LF1RF_1RD1RG_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LC_---1RD_1RE0RD_0RF1LF_1LD1LG_1RC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_648_06 : ~halts (TM_from_str "1RB0RE_1LC0RC_---1LD_1RA0LG_1RA1RF_1LE0LC_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LC_---1RD_1LA0RG_1LA1LF_1RE0RC_1LF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_648_07 : ~halts (TM_from_str "1RB0RE_1LC0RC_0RF0LD_0LE1LA_1LB0LD_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LC_0LF0RD_0RE1RA_1RB0RD_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_648_08 : ~halts (TM_from_str "1RB0RE_1LC0RC_1LD1RB_1LE1RA_0RC0LF_0LG---_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LC_1RD1LB_1RE1LA_0LC0RF_0RG---_1LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_648_09 : ~halts (TM_from_str "1RB0RE_1LC0RC_1LD1RC_0LE0RA_1LA0LF_1LE1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LC_1RD1LC_0RE0LA_1RA0RF_1RE1RG_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_648_10 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA0LD_0LC0LB_1LE0RF_1LC1RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LC_1LA0RD_0RC0RB_1RE0LF_1RC1LG_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_648_11 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA0LD_1LB0LF_---0RF_1LB1RG_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LC_1LA0RD_1RB0RF_---0LF_1RB1LG_1LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_648_12 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA0LD_1LB1LE_0LB1RF_1RE0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LC_1LA0RD_1RB1RE_0RB1LF_1LE0LG_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_648_13 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA1LD_0LB1LG_0LE1LF_0RB1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LC_1LA1RD_0RB1RG_0RE1RF_0LB1RG_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_648_14 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA1LD_0RD0LC_1RF0RG_0LA1LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LC_1LA1RD_0LD0RC_1LF0LG_0RA1RF_---1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_648_15 : ~halts (TM_from_str "1RB0RE_1LC0RC_1RA1LD_1RB0LD_0LF1RF_1LD0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LC_1LA1RD_1LB0RD_0RF1LF_1RD0LG_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_648_16 : ~halts (TM_from_str "1RB0RE_1LC0RD_0LD1LD_1RA0LF_0LD1RF_1RG0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_0RD1RD_1LA0RF_0RD1LF_1LG0RD_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_648_17 : ~halts (TM_from_str "1RB0RE_1LC0RD_0LE1LD_1LC0RA_1LF0LE_1RD1LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_0RE1RD_1RC0LA_1RF0RE_1LD1RG_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_648_18 : ~halts (TM_from_str "1RB0RE_1LC0RD_0LF1LD_1RA0RF_1RD1LC_1LA0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_0RF1RD_1LA0LF_1LD1RC_1RA0RG_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_648_19 : ~halts (TM_from_str "1RB0RE_1LC0RD_0RB1LD_1RA0LF_0RG1RF_1RD0LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_0LB1RD_1LA0RF_0LG1LF_1LD0RD_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_648_20 : ~halts (TM_from_str "1RB0RE_1LC0RD_0RD1LB_1RA0RA_1LG0LF_1LE---_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_0LD1RB_1LA0LA_1RG0RF_1RE---_1LD0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_648_21 : ~halts (TM_from_str "1RB0RE_1LC0RD_0RD1LD_1RA0LF_0RG1RF_1RD0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_0LD1RD_1LA0RF_0LG1LF_1LD0RD_0RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_648_22 : ~halts (TM_from_str "1RB0RE_1LC0RD_0RE1LD_0LC0RF_0LF0LD_1RG0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_0LE1RD_0RC0LF_0RF0RD_1LG0RD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_648_23 : ~halts (TM_from_str "1RB0RE_1LC0RD_0RE1LD_0LC0RF_0LF0LE_1RG0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_0LE1RD_0RC0LF_0RF0RE_1LG0RD_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_648_24 : ~halts (TM_from_str "1RB0RE_1LC0RD_0RF1LD_1RA0LF_0RG1RF_1RD0LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_0LF1RD_1LA0RF_0LG1LF_1LD0RD_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
