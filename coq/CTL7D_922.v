(* CTL7D_922.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 922) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_922_00 : ~halts (TM_from_str "1RB0RG_1LC0RB_1LF1LD_0RD0LE_0RF---_1LG1LB_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LB_1RF1RD_0LD0RE_0LF---_1RG1RB_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_922_01 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LE0LD_1RE0LA_1RF0LC_1RA0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_1RE0RD_1LE0RA_1LF0RC_1LA0LE_0RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_922_02 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD1LC_0RE0RD_1RF0LB_---1RA_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_0RD1RC_0LE0LD_1LF0RB_---1LA_1RG1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_922_03 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LD_1RA0LC_0RF0LG_0LD0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RD_1LA0RC_0LF0RG_0RD0RC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_922_04 : ~halts (TM_from_str "1RB0RG_1LC0RF_---1LD_1RE0LE_1LA1LD_1RA1LF_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_---1RD_1LE0RE_1RA1RD_1LA1RF_0LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_922_05 : ~halts (TM_from_str "1RB0RG_1LC0RG_---0LD_0LE1LF_1RA1LE_1LG0LB_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LG_---0RD_0RE1RF_1LA1RE_1RG0RB_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_922_06 : ~halts (TM_from_str "1RB0RG_1LC1LB_1RF1LD_1RE1LD_0LB1LE_0RG1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_1LF1RD_1LE1RD_0RB1RE_0LG1LF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_922_07 : ~halts (TM_from_str "1RB0RG_1LC1LD_0LE0LD_0LB1RE_0RF0RA_0RD0LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RD_0RE0RD_0RB1LE_0LF0LA_0LD0RF_---0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_922_08 : ~halts (TM_from_str "1RB0RG_1LC1LE_0RE0LD_1RC0LC_0LB1RF_1RA0RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RE_0LE0RD_1LC0RC_0RB1LF_1LA0LD_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_922_09 : ~halts (TM_from_str "1RB0RG_1LC1LG_1RF0RD_1RG0LE_1LF---_1LD0LB_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RG_1LF0LD_1LG0RE_1RF---_1RD0RB_1LA0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_922_10 : ~halts (TM_from_str "1RB0RG_1LC1LG_1RF1LD_1LE1LE_0LC1LB_0RA---_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RG_1LF1RD_1RE1RE_0RC1RB_0LA---_0RE1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_922_11 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RB1LD_0RE1LG_---0LF_1LC1LE_1LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1LB1RD_0LE1RG_---0RF_1RC1RE_1RF1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_922_12 : ~halts (TM_from_str "1RB0RG_1LC1RD_1RE0LD_1LC0LB_0RF0RC_1RA0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_1LE0RD_1RC0RB_0LF0LC_1LA0LA_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_922_13 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LE0LD_0LC0RA_1RF0RC_0RA1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1RE0RD_0RC0LA_1LF0LC_0LA1LB_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_922_14 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RD0LC_0LE1RF_1RA1LF_0LB0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1LD0RC_0RE1LF_1LA1RF_0RB0RE_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_922_15 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RD0LD_1RA1LF_0RF0RE_0LA0LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1LD0RD_1LA1RF_0LF0LE_0RA0RC_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_922_16 : ~halts (TM_from_str "1RB0RG_1LC1RF_---1RD_1LE0LE_1LF1LD_1RG0RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_---1LD_1RE0RE_1RF1RD_1LG0LC_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_922_17 : ~halts (TM_from_str "1RB0RG_1LC1RG_1LD0LC_0LE0LG_1RF0RG_1RE---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LG_1RD0RC_0RE0RG_1LF0LG_1LE---_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_922_18 : ~halts (TM_from_str "1RB0RG_1RC---_1LC1LD_1LF0RE_1RA0LD_1LE0LC_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RC1RD_1RF0LE_1LA0RD_1RE0RC_1LD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_922_19 : ~halts (TM_from_str "1RB0RG_1RC---_1RD1LE_1RE1RG_1LF0RD_1RA0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1LD1RE_1LE1LG_1RF0LD_1LA0RG_1RF0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_922_20 : ~halts (TM_from_str "1RB0RG_1RC0LA_1LD1LE_1RA0LC_0LF0LE_0RD1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RA_1RD1RE_1LA0RC_0RF0RE_0LD1LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_922_21 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD1RA_1RE0RB_1LB0LF_1RF1LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1LD1LA_1LE0LB_1RB0RF_1LF1RE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_922_22 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0LC_1RF1LE_0LD1LB_---1RB_1LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0RC_1LF1RE_0RD1RB_---1LB_1RC1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_922_23 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0RB_1RE0LD_0RF0LB_0LG1RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0LB_1LE0RD_0LF0RB_0RG1LD_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_922_24 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD1RC_1LE0RF_1RB0LF_1LE0LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1LD1LC_1RE0LF_1LB0RF_1RE0RE_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
