(* CTL7D_1673.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1673) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1673_00 : ~halts (TM_from_str "1RB1RE_1LC1LG_0RA1LD_1RA1LF_0RE0RD_1RG---_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RG_0LA1RD_1LA1RF_0LE0LD_1LG---_0RC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1673_01 : ~halts (TM_from_str "1RB1RE_1LC1LG_0RE0LD_0RB1LF_0RA1RC_0LB---_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RG_0LE0RD_0LB1RF_0LA1LC_0RB---_1LB0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1673_02 : ~halts (TM_from_str "1RB1RE_1LC1LG_1LA1RD_0RC1LE_1LG0LF_1RD0LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RG_1RA1LD_0LC1RE_1RG0RF_1LD0RD_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1673_03 : ~halts (TM_from_str "1RB1RE_1LC1LG_1LE0RD_---1RC_1LF0LB_1RA1RG_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RG_1RE0LD_---1LC_1RF0RB_1LA1LG_0RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1673_04 : ~halts (TM_from_str "1RB1RE_1LC1LG_1RA0LD_0LC1LB_---0RF_0RG1RC_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RG_1LA0RD_0RC1RB_---0LF_0LG1LC_1RD0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1673_05 : ~halts (TM_from_str "1RB1RE_1LC1LG_1RA0LD_1LB1LD_0RE1RF_1RC1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RG_1LA0RD_1RB1RD_0LE1LF_1LC1LE_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1673_06 : ~halts (TM_from_str "1RB1RE_1LC1LG_1RA0LD_1RE0LF_1RC1LC_---0LB_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RG_1LA0RD_1LE0RF_1LC1RC_---0RB_0LG0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1673_07 : ~halts (TM_from_str "1RB1RE_1LC1LG_1RE0LD_0LC---_0RF0RA_0LG0RC_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RG_1LE0RD_0RC---_0LF0LA_0RG0LC_1RB0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1673_08 : ~halts (TM_from_str "1RB1RE_1LC1LG_1RG0RD_0RF1LE_1LD0RB_---0LB_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RG_1LG0LD_0LF1RE_1RD0LB_---0RB_0LC1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1673_09 : ~halts (TM_from_str "1RB1RE_1LC1RA_---1LD_0LE1LG_0RF1RB_1RE0LG_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_---1RD_0RE1RG_0LF1LB_1LE0RG_0RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1673_10 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LA1LD_1LA1LF_0LE0RB_0LG0LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0RA1RD_1RA1RF_0RE0LB_0RG0RD_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1673_11 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LD0LC_1LE1LD_1RF0LB_0RG1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0RD0RC_1RE1RD_1LF0RB_0LG1LF_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1673_12 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LD0LC_1LE1LD_1RF1RB_0RG0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0RD0RC_1RE1RD_1LF1LB_0LG0RA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1673_13 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LD0LC_1LE1LD_1RF1RB_0RG1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0RD0RC_1RE1RD_1LF1LB_0LG1LF_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1673_14 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LD1LD_1LE0RG_1RF1LD_---0RA_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0RD1RD_1RE0LG_1LF1RD_---0LA_0RD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1673_15 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LD1LD_1RE0LA_0RG0LF_0LB1LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0RD1RD_1LE0RA_0LG0RF_0RB1RC_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1673_16 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LD1LD_1RE0LA_0RG0LF_1RB1LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0RD1RD_1LE0RA_0LG0RF_1LB1RC_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1673_17 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LD1LD_1RE1LG_0RG0LF_---1LC_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0RD1RD_1LE1RG_0LG0RF_---1RC_1LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1673_18 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LD1RD_1LD1LE_1RG0LF_1RD1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0RD1LD_1RD1RE_1LG0RF_1LD1RC_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1673_19 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LE1LD_1LC1LG_0RF0RB_1RB---_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0RE1RD_1RC1RG_0LF0LB_1LB---_0RG0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1673_20 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LF0LD_1LA1RB_1RB0RB_0LG0LE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0RF0RD_1RA1LB_1LB0LB_0RG0RE_---1RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1673_21 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LF0LD_1LA1RB_1RB0RB_0LG0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0RF0RD_1RA1LB_1LB0LB_0RG0RE_---1LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1673_22 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LF0LD_1LA1RB_1RB0RB_0LG0LE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0RF0RD_1RA1LB_1LB0LB_0RG0RE_---1LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1673_23 : ~halts (TM_from_str "1RB1RE_1LC1RA_0LG1LD_1LE0RC_0LF0RB_1RF0LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0RG1RD_1RE0LC_0RF0LB_1LF0RB_---1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1673_24 : ~halts (TM_from_str "1RB1RE_1LC1RA_0RA0LD_1LA1LE_0LG0LF_0LC0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_0LA0RD_1RA1RE_0RG0RF_0RC0RC_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
