(* CTL7D_093.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 93) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_093_00 : ~halts (TM_from_str "1RB0RC_1RC1RG_1LD0RF_0LE0RA_1LF0RD_0LA0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LG_1RD0LF_0RE0LA_1RF0LD_0RA0RD_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_093_01 : ~halts (TM_from_str "1RB0RD_0LC0LA_---0LD_1LE1LC_0LF0LB_1RF0RG_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RA_---0RD_1RE1RC_0RF0RB_1LF0LG_1RE1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_093_02 : ~halts (TM_from_str "1RB0RD_0LC0LB_1RF1RD_1LA1RE_1LE1LB_1RC0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RB_1LF1LD_1RA1LE_1RE1RB_1LC0LG_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_093_03 : ~halts (TM_from_str "1RB0RD_0LC0LE_1RA1LD_0RB0RG_1LB0RF_0RC---_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RE_1LA1RD_0LB0LG_1RB0LF_0LC---_1RC1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_093_04 : ~halts (TM_from_str "1RB0RD_0LC0LG_1RD1LB_1RE0RA_0RG1RF_0RD---_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RG_1LD1RB_1LE0LA_0LG1LF_0LD---_1RB0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_093_05 : ~halts (TM_from_str "1RB0RD_0LC0RA_0LD1LC_0RE0LF_1RA1RG_1RE0RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LA_0RD1RC_0LE0RF_1LA1LG_1LE0LB_---0RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_093_06 : ~halts (TM_from_str "1RB0RD_0LC0RA_1LG1RD_1LE1RG_1RB0LF_0LG---_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LA_1RG1LD_1RE1LG_1LB0RF_0RG---_0LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_093_07 : ~halts (TM_from_str "1RB0RD_0LC0RF_1LD1LC_0LE1LG_1LA0RG_0RA---_0RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LF_1RD1RC_0RE1RG_1RA0LG_0LA---_0LG0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_093_08 : ~halts (TM_from_str "1RB0RD_0RC---_0RD1LF_1RE1LD_0RF1RA_1RG0LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_0LD1RF_1LE1RD_0LF1LA_1LG0RG_1RF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_093_09 : ~halts (TM_from_str "1RB0RD_0RC---_1LD1RD_0LE1LD_0LF0LC_1RF0RG_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC---_1RD1LD_0RE1RD_0RF0RC_1LF0LG_0LC0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_093_10 : ~halts (TM_from_str "1RB0RD_0RC0LD_1LD---_1RE0RF_1RA0LF_1LE1LG_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RD_1RD---_1LE0LF_1LA0RF_1RE1RG_0RE1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_093_11 : ~halts (TM_from_str "1RB0RD_0RC0LD_1RD0LE_0LD1LC_1RF1LE_1RG1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RD_1LD0RE_0RD1RC_1LF1RE_1LG1RF_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_093_12 : ~halts (TM_from_str "1RB0RD_0RC0LE_0RD0RE_1LD1RC_0LA0LF_1LG---_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RE_0LD0LE_1RD1LC_0RA0RF_1RG---_1RC1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_093_13 : ~halts (TM_from_str "1RB0RD_0RC0LE_1LD1RA_1LB0RB_0LF0RG_1LC1LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RE_1RD1LA_1RB0LB_0RF0LG_1RC1RE_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_093_14 : ~halts (TM_from_str "1RB0RD_0RC0LE_1LD1RA_1LB0RB_0LF1LB_1LC1LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RE_1RD1LA_1RB0LB_0RF1RB_1RC1RG_0RF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_093_15 : ~halts (TM_from_str "1RB0RD_0RC0LG_0LD0LA_1LE---_1RF0LB_1RA0RE_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RG_0RD0RA_1RE---_1LF0RB_1LA0LE_1RC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_093_16 : ~halts (TM_from_str "1RB0RD_0RC0RE_1RD---_1LE0LD_1RG1LF_0RD0LE_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LE_1LD---_1RE0RD_1LG1RF_0LD0RE_1LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_093_17 : ~halts (TM_from_str "1RB0RD_0RC0RF_1LD---_1LE1RA_1LF0LB_1LG0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LF_1RD---_1RE1LA_1RF0RB_1RG0RF_0LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_093_18 : ~halts (TM_from_str "1RB0RD_0RC0RF_1RD0LD_1LC0LE_1LB0RF_1RA1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LF_1LD0RD_1RC0RE_1RB0LF_1LA1LG_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_093_19 : ~halts (TM_from_str "1RB0RD_0RC0RF_1RD0LE_1LC0LB_1LC0LG_1RA0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LF_1LD0RE_1RC0RB_1RC0RG_1LA0LG_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_093_20 : ~halts (TM_from_str "1RB0RD_0RC0RG_1LD1LF_0LE0RF_1RG0LF_1RC0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LG_1RD1RF_0RE0LF_1LG0RF_1LC0RC_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_093_21 : ~halts (TM_from_str "1RB0RD_0RC0RG_1RD0LD_1LC0LE_1LB1RF_0LB---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LG_1LD0RD_1RC0RE_1RB1LF_0RB---_1LA0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_093_22 : ~halts (TM_from_str "1RB0RD_0RC1LG_0RD1RA_1LE1RD_0LF1LB_0LA0LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RG_0LD1LA_1RE1LD_0RF1RB_0RA0RF_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_093_23 : ~halts (TM_from_str "1RB0RD_0RC1LG_1RD0LD_1LE1RA_1LF1LE_1RA0LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RG_1LD0RD_1RE1LA_1RF1RE_1LA0RB_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_093_24 : ~halts (TM_from_str "1RB0RD_0RC1RA_1LC1RA_0RE0LE_1LF0RG_0LA0LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LA_1RC1LA_0LE0RE_1RF0LG_0RA0RE_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
