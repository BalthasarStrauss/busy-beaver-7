(* CTL7D_3945.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3945) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3945_00 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RE_1LA0LA_1RF---_1RA1RG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0LE_1RA0RA_1LF---_1LA1LG_1LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3945_01 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD1RE_1LA0LA_0LE1RF_0RG---_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD1LE_1RA0RA_0RE1LF_0LG---_0RC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3945_02 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD1RE_1LA0LA_0RF0RA_0LC0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD1LE_1RA0RA_0LF0LA_0RC0LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3945_03 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1LF_1LA0LE_1LB1LD_0RD0LG_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD1RF_1RA0RE_1RB1RD_0LD0RG_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3945_04 : ~halts (TM_from_str "1RB0LD_1RC0RB_0LD0RD_0LG1LE_0LA1LF_1LC---_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_0RD0LD_0RG1RE_0RA1RF_1RC---_0LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3945_05 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LD0RA_1LA0LE_1LD1LF_1LG---_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1RD0LA_1RA0RE_1RD1RF_1RG---_0RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3945_06 : ~halts (TM_from_str "1RB0LD_1RC0RD_0RD0LC_1LE0RA_1LF1LG_1LA0LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LD_0LD0RC_1RE0LA_1RF1RG_1RA0RE_1RF---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3945_07 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0LF_1RF0LC_1RA1RG_1LC1RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0RF_1LF0RC_1LA1LG_1RC1LE_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3945_08 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LB_1RF0LE_1LD1RC_1RG0RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RB_1LF0RE_1RD1LC_1LG0LD_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3945_09 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1LF_0LC0LB_0RA---_1RF1RG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1RF_0RC0RB_0LA---_1LF1LG_1RD0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3945_10 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_0LG0LE_1RA1LD_0RE---_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1LF_0RG0RE_1LA1RD_0LE---_0LB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3945_11 : ~halts (TM_from_str "1RB0LD_1RC0RE_1RD0LG_1LA0LD_1RF---_1RA0RD_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1LD0RG_1RA0RD_1LF---_1LA0LD_1LA1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3945_12 : ~halts (TM_from_str "1RB0LD_1RC0RF_0LD---_1LA1LE_1LD1LA_1RA0RG_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_0RD---_1RA1RE_1RD1RA_1LA0LG_1LE1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3945_13 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RA_1LC0LE_0RD0LG_0RB1LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0LA_1RC0RE_0LD0RG_0LB1RB_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3945_14 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1LE_0LC0LE_0RF0LB_0LB0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA1RE_0RC0RE_0LF0RB_0RB0RC_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3945_15 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LA0LE_1RE0LC_1RF0RG_0RC1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RC_1RA0RE_1LE0RC_1LF0LG_0LC1LD_1LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3945_16 : ~halts (TM_from_str "1RB0LD_1RC1LC_1LD1RE_1LA0LA_0RF0RA_1RA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RC_1RD1LE_1RA0RA_0LF0LA_1LA1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3945_17 : ~halts (TM_from_str "1RB0LD_1RC1LE_0RD0RG_1LE0RB_0LF0LA_1LA0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_0LD0LG_1RE0LB_0RF0RA_1RA0RC_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3945_18 : ~halts (TM_from_str "1RB0LD_1RC1LE_1LA---_0RE0LB_1LF1RA_1RG0RE_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RE_1RA---_0LE0RB_1RF1LA_1LG0LE_1RD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3945_19 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0LG_1LB0LE_1RG0LF_1LE0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0RG_1RB0RE_1LG0RF_1RE0RA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3945_20 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0LG_1RB0LE_1RG0LF_1LE0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0RG_1LB0RE_1LG0RF_1RE0RA_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3945_21 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RA_1RB1LE_0LF1LA_1LB0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LA_1LB1RE_0RF1RA_1RB0RG_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3945_22 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD0RE_1RA0LA_0RF0RG_0LD1RF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD0LE_1LA0RA_0LF0LG_0RD1LF_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3945_23 : ~halts (TM_from_str "1RB0LD_1RC1RB_1RD0RB_0LE0LF_---1LA_1LG1LD_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1LD0LB_0RE0RF_---1RA_1RG1RD_1LC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3945_24 : ~halts (TM_from_str "1RB0LD_1RC1RE_1RD0RA_1LA1LC_1RF---_0LG0RG_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LE_1LD0LA_1RA1RC_1LF---_0RG0LG_1LA0LC") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
