(* CTL7D_6636.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6636) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6636_00 : ~halts (TM_from_str "1RB---_0LB1RC_1RD1RF_0RE0RA_1LF1RF_0LG0RE_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_1LD1LF_0LE0LA_1RF1LF_0RG0LE_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6636_01 : ~halts (TM_from_str "1RB---_0LC1RF_1LD1LB_0RE0LB_1LG0RA_0RB0RD_0RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_1RD1RB_0LE0RB_1RG0LA_0LB0LD_0LG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6636_02 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LC_1LE0RF_0RG0LF_1LE0LF_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD0RC_1RE0LF_0LG0RF_1RE0RF_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6636_03 : ~halts (TM_from_str "1RB---_0RC0RE_0LD1LF_1LE0LB_0RF0LD_1LG1RA_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD1RF_1RE0RB_0LF0RD_1RG1LA_0RC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6636_04 : ~halts (TM_from_str "1RB---_0RC0RG_1RD1RF_1RE0RA_1LF0LF_1RD0LG_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_1LD1LF_1LE0LA_1RF0RF_1LD0RG_0RE0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6636_05 : ~halts (TM_from_str "1RB---_1LC0LC_0RD0LB_0LE1RE_0RF0RA_1RG0RF_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RC_0LD0RB_0RE1LE_0LF0LA_1LG0LF_1LD0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6636_06 : ~halts (TM_from_str "1RB---_1RC0LC_0LD0RG_0RF0LE_1LD1RE_0RA1RB_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_0RD0LG_0LF0RE_1RD1LE_0LA1LB_1LF1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6636_07 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0RF_0RC1LE_0LD1LE_1RG1LB_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD0LF_0LC1RE_0RD1RE_1LG1RB_0LA1LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6636_08 : ~halts (TM_from_str "1RB---_1RC0LD_0LD0RE_1LB1LD_1RF1LB_0RA1RG_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_0RD0LE_1RB1RD_1LF1RB_0LA1LG_1LC0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6636_09 : ~halts (TM_from_str "1RB---_1RC0LD_1RD1LD_0LE0RF_0RC1LE_1RG1LC_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_1LD1RD_0RE0LF_0LC1RE_1LG1RC_0LA1LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6636_10 : ~halts (TM_from_str "1RB---_1RC0LE_0LD0RG_0RB1LD_0LF0RG_0RA1RB_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0RD0LG_0LB1RD_0RF0LG_0LA1LB_1LF1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6636_11 : ~halts (TM_from_str "1RB---_1RC0RF_0RD0RA_1LE1RG_0RF0LG_0LA1LG_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_0LD0LA_1RE1LG_0LF0RG_0RA1RG_0RE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6636_12 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LG_0RG0LE_1LB1LF_1LB0LE_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RG_0LG0RE_1RB1RF_1RB0RE_1RF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6636_13 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0LE_0RE1LC_1LB0RA_0RG0LD_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0RD0RE_0LE1RC_1RB0LA_0LG0RD_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6636_14 : ~halts (TM_from_str "1RB0LA_0RC0RD_0LD1RE_1LA0RG_1RF---_1RD1LG_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LD_0RD1LE_1RA0LG_1LF---_1LD1RG_1LE0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6636_15 : ~halts (TM_from_str "1RB0LA_1RC1LC_1LD1RE_0LD1LA_0RF0RC_---0RG_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RC_1RD1LE_0RD1RA_0LF0LC_---0LG_1RA1RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6636_16 : ~halts (TM_from_str "1RB0LB_0LC1RA_0LE1LD_1LE0RF_1RC1LA_---1RG_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LA_0RE1RD_1RE0LF_1LC1RA_---1LG_1LD1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6636_17 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LD1LC_0LE0RA_1RA---_1RG1LA_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1RD1RC_0RE0LA_1LA---_1LG1RA_0LE1LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6636_18 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD1RC_0RE1RG_1LF1RF_1LA---_1LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD1LC_0LE1LG_1RF1LF_1RA---_1RC0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6636_19 : ~halts (TM_from_str "1RB0LC_0RC---_1LD1RE_0LA0RF_1LF0RG_0RD1LC_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1RD1LE_0RA0LF_1RF0LG_0LD1RC_1LB1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6636_20 : ~halts (TM_from_str "1RB0LC_1LC0RE_1RE0LD_1LA0LD_1LF0RB_1LG---_0RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1LE0RD_1RA0RD_1RF0LB_1RG---_0LG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6636_21 : ~halts (TM_from_str "1RB0LC_1RC---_1LD1RE_1RE0LD_0RF1LE_1LG0RG_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD1LE_1LE0RD_0LF1RE_1RG0LG_0RA1LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6636_22 : ~halts (TM_from_str "1RB0LC_1RC0RF_0LD1RF_---1LE_0LA1LE_0LE0RG_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_0RD1LF_---1RE_0RA1RE_0RE0LG_0LB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6636_23 : ~halts (TM_from_str "1RB0LD_1LC---_0RE1LD_0LC1LD_0RF0LF_1RA1RG_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_0LE1RD_0RC1RD_0LF0RF_1LA1LG_1LE0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6636_24 : ~halts (TM_from_str "1RB0LD_1LC0LG_0RA1LB_1RE0RC_1LF1RA_---1RE_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RG_0LA1RB_1LE0LC_1RF1LA_---1LE_1RF1RB") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
