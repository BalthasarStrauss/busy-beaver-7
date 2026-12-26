(* CTL7D_1560.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1560) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1560_00 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LG0RA_1LE0RB_1LA0LF_0LC---_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1RG0LA_1RE0LB_1RA0RF_0RC---_0RE0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1560_01 : ~halts (TM_from_str "1RB1RD_1LC0RA_1LG0RD_1RA1LE_0LF0LB_1LD1RB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1RG0LD_1LA1RE_0RF0RB_1RD1LB_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1560_02 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RA1LD_1LE0LG_1LF1LB_0RE0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1LA1RD_1RE0RG_1RF1RB_0LE0RE_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1560_03 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RB1LA_1LE0RF_0LB1LF_0RG0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1LB1RA_1RE0LF_0RB1RF_0LG0RB_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1560_04 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RB1LB_0RC0LE_1LF0LE_1LG0RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1LB1RB_0LC0RE_1RF0RE_1RG0LC_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1560_05 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RB1LB_0RC0LE_1LF0LE_1LG1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1LB1RB_0LC0RE_1RF0RE_1RG1RC_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1560_06 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RB1LB_1LE0RB_0LF0LD_1RB0LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1LB1RB_1RE0LB_0RF0RD_1LB0RG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1560_07 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RB1LC_1LE0RF_0LB1LF_0RG0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1LB1RC_1RE0LF_0RB1RF_0LG0RB_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1560_08 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RC1LD_1LE0RF_1LF0LD_0LG1RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1LC1RD_1RE0LF_1RF0RD_0RG1LA_0RB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1560_09 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RD1LC_1RF0LE_0LC1LD_1RG1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1LD1RC_1LF0RE_0RC1RD_1LG1LA_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1560_10 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RE1LD_1RB1LC_1RB1LF_---0LG_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1LE1RD_1LB1RC_1LB1RF_---0RG_1LD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1560_11 : ~halts (TM_from_str "1RB1RD_1LC0RA_1RE1LD_1RB1LC_1RB1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_1LE1RD_1LB1RC_1LB1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1560_12 : ~halts (TM_from_str "1RB1RD_1LC0RB_0LE0LD_0RA1LG_0RA1LF_1RD0LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LB_0RE0RD_0LA1RG_0LA1RF_1LD0RC_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1560_13 : ~halts (TM_from_str "1RB1RD_1LC0RB_0LE1LD_1LA0LC_0RA1LF_0LG---_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LB_0RE1RD_1RA0RC_0LA1RF_0RG---_0RE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1560_14 : ~halts (TM_from_str "1RB1RD_1LC0RB_0RD0LB_1LE1RA_0RA0LF_---0LG_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LB_0LD0RB_1RE1LA_0LA0RF_---0RG_0RE1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1560_15 : ~halts (TM_from_str "1RB1RD_1LC0RB_0RE1RA_0RB1RC_---1LF_1LG0LA_0LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LB_0LE1LA_0LB1LC_---1RF_1RG0RA_0RF1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1560_16 : ~halts (TM_from_str "1RB1RD_1LC0RB_1LD1LA_1RE0LG_0RE1RF_---0RG_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LB_1RD1RA_1LE0RG_0LE1LF_---0LG_1LA1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1560_17 : ~halts (TM_from_str "1RB1RD_1LC0RB_1LG0LD_1RE0RA_1LF---_1RB0LC_1RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LB_1RG0RD_1LE0LA_1RF---_1LB0RC_1LD1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1560_18 : ~halts (TM_from_str "1RB1RD_1LC0RB_1RA0LD_0LE1RG_0LF0RG_1LC0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LB_1LA0RD_0RE1LG_0RF0LG_1RC0RC_0LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1560_19 : ~halts (TM_from_str "1RB1RD_1LC0RB_1RA0LD_1LE1RF_0LC0LB_0RD0RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LB_1LA0RD_1RE1LF_0RC0RB_0LD0LG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1560_20 : ~halts (TM_from_str "1RB1RD_1LC0RB_1RD0LB_0LF0RE_1LF1RG_1RA0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LB_1LD0RB_0RF0LE_1RF1LG_1LA0RE_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1560_21 : ~halts (TM_from_str "1RB1RD_1LC0RC_---0RD_0LE1LD_1RF0LF_1RG1LC_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LC_---0LD_0RE1RD_1LF0RF_1LG1RC_1RA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1560_22 : ~halts (TM_from_str "1RB1RD_1LC0RC_0RG1RA_1LE1LB_1LF1LF_0LA0LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LC_0LG1LA_1RE1RB_1RF1RF_0RA0RE_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1560_23 : ~halts (TM_from_str "1RB1RD_1LC0RC_1LA1RC_---1RE_1RF0RA_1LG1LF_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LC_1RA1LC_---1LE_1LF0LA_1RG1RF_0RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1560_24 : ~halts (TM_from_str "1RB1RD_1LC0RC_1RA1LA_1LE0RA_---1LF_0LE0LG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LC_1LA1RA_1RE0LA_---1RF_0RE0RG_0RA0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
