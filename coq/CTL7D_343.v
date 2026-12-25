(* CTL7D_343.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 343) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_343_00 : ~halts (TM_from_str "1RB0LE_1LC0RB_1RD1LA_1LE1RA_---1LF_0LC1LG_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LB_1LD1RA_1RE1LA_---1RF_0RC1RG_1LE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_343_01 : ~halts (TM_from_str "1RB0LE_1LC0RB_1RD1LD_1RD1LE_0LA0LF_1RA1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LB_1LD1RD_1LD1RE_0RA0RF_1LA1RG_---0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_343_02 : ~halts (TM_from_str "1RB0LE_1LC0RB_1RD1RC_1LA1RA_1RF0LF_0LG1LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LB_1LD1LC_1RA1LA_1LF0RF_0RG1RD_---1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_343_03 : ~halts (TM_from_str "1RB0LE_1LC0RC_1LF0RD_1RE1LD_---1RC_1LD0LG_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LC_1RF0LD_1LE1RD_---1LC_1RD0RG_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_343_04 : ~halts (TM_from_str "1RB0LE_1LC0RC_1LF0RD_1RE1LD_---1RC_1RD0LG_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LC_1RF0LD_1LE1RD_---1LC_1LD0RG_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_343_05 : ~halts (TM_from_str "1RB0LE_1LC0RC_1RA0LD_1RC0LF_1LA1LA_0LG---_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LC_1LA0RD_1LC0RF_1RA1RA_0RG---_1RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_343_06 : ~halts (TM_from_str "1RB0LE_1LC0RC_1RD1LA_0RB1RE_1RF0LE_1RB0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LC_1LD1RA_0LB1LE_1LF0RE_1LB0LG_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_343_07 : ~halts (TM_from_str "1RB0LE_1LC0RC_1RF1LD_0RA1LE_1RA0LC_0RE1RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LC_1LF1RD_0LA1RE_1LA0RC_0LE1LG_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_343_08 : ~halts (TM_from_str "1RB0LE_1LC0RC_1RG0LD_1RE0LF_1LD---_0LC0RF_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LC_1LG0RD_1LE0RF_1RD---_0RC0LF_0LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_343_09 : ~halts (TM_from_str "1RB0LE_1LC0RC_1RG0LD_1RE0LF_1LD---_0LC1RG_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LC_1LG0RD_1LE0RF_1RD---_0RC1LG_0LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_343_10 : ~halts (TM_from_str "1RB0LE_1LC0RD_---1LA_1RA1RD_0LG1LF_1LC1LE_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_---1RA_1LA1LD_0RG1RF_1RC1RE_1LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_343_11 : ~halts (TM_from_str "1RB0LE_1LC0RD_---1LA_1RE1RD_1LC0RF_0LA1LG_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_---1RA_1LE1LD_1RC0LF_0RA1RG_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_343_12 : ~halts (TM_from_str "1RB0LE_1LC0RD_0LD1LB_1RE0LC_0RF---_0RC0RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_0RD1RB_1LE0RC_0LF---_0LC0LG_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_343_13 : ~halts (TM_from_str "1RB0LE_1LC0RD_0LE1RB_1LC1RD_0RG0LF_1LE0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_0RE1LB_1RC1LD_0LG0RF_1RE0RA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_343_14 : ~halts (TM_from_str "1RB0LE_1LC0RD_0LG1LA_1RA0RD_1LB1LF_1LG---_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_0RG1RA_1LA0LD_1RB1RF_1RG---_0LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_343_15 : ~halts (TM_from_str "1RB0LE_1LC0RD_0RE1LA_1RA0RD_1LF1LB_1LG---_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_0LE1RA_1LA0LD_1RF1RB_1RG---_0RC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_343_16 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA0LC_1LA1RD_0LF0RG_---1RA_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA0RC_1RA1LD_0RF0LG_---1LA_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_343_17 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LC_1RB1LA_1LC1LF_0LG0RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RC_1LB1RA_1RC1RF_0RG0LF_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_343_18 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LC_1RE0RC_1LF0LG_---1LB_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RC_1LE0LC_1RF0RG_---1RB_1RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_343_19 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LD1LA_1RB1RE_1RF0LC_0LC0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RD1RA_1LB1LE_1LF0RC_0RC0LG_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_343_20 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LF0LD_1RE0LA_0RB1LB_0RC1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RF0RD_1LE0RA_0LB1RB_0LC1RG_0RA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_343_21 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LG1RD_0RB1LA_1LF0LD_1LC1LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1RG1LD_0LB1RA_1RF0RD_1RC1RF_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_343_22 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RD0LB_0RA1LE_1RD0LF_1RC1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LD_1LD0RB_0LA1RE_1LD0RF_1LC1RG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_343_23 : ~halts (TM_from_str "1RB0LE_1LC0RE_0LD0LC_1RD1LA_0RG1RF_1RB---_0LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_0RD0RC_1LD1RA_0LG1LF_1LB---_0RB0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_343_24 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RA1LD_1LA---_0LF0LC_1RC1LG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_0LA1RD_1RA---_0RF0RC_1LC1RG_1LA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
