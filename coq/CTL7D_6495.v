(* CTL7D_6495.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6495) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6495_00 : ~halts (TM_from_str "1RB---_0LB1RC_1RD1RE_1LC0RA_0LG0RF_1LE1RE_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1LC_1LD1LE_1RC0LA_0RG0LF_1RE1LE_1LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6495_01 : ~halts (TM_from_str "1RB---_0LC0RB_1RA1LD_0LE0LG_0RF1LC_1RF1LB_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LB_1LA1RD_0RE0RG_0LF1RC_1LF1RB_0LA0RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6495_02 : ~halts (TM_from_str "1RB---_0LC1RF_0RG0LD_1LE1RC_1RF0LC_1RD0RA_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LF_0LG0RD_1RE1LC_1LF0RC_1LD0LA_0RD0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6495_03 : ~halts (TM_from_str "1RB---_0LC1RG_1LF0LD_0RE1RE_1LB0RA_0RE0LB_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LG_1RF0RD_0LE1LE_1RB0LA_0LE0RB_0LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6495_04 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LF_1LE0LB_0RF0LD_1LG1RA_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD0RF_1RE0RB_0LF0RD_1RG1LA_0RC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6495_05 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LG_1LE0LB_0RF0LD_1LC1RA_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD0RG_1RE0RB_0LF0RD_1RC1LA_0RG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6495_06 : ~halts (TM_from_str "1RB---_0RC0RE_0LD0LG_1LE0LD_0RF0LD_1LC1RA_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_0RD0RG_1RE0RD_0LF0RD_1RC1LA_0RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6495_07 : ~halts (TM_from_str "1RB---_1LC1RF_0LD0LB_0LE0LB_1RE1LC_0RG1LD_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0RD0RB_0RE0RB_1LE1RC_0LG1RD_1LD0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6495_08 : ~halts (TM_from_str "1RB---_1RC0RD_1LB0LF_1RF0LE_1LD0LE_1LE0LG_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RB0RF_1LF0RE_1RD0RE_1RE0RG_1LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6495_09 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0RG_1RE0LD_1RF0RC_1LC0LC_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1RD0LG_1LE0RD_1LF0LC_1RC0RC_1LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6495_10 : ~halts (TM_from_str "1RB---_1RC1RD_0RD0RA_1LE1RE_0LF0RG_1RD0LE_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_0LD0LA_1RE1LE_0RF0LG_1LD0RE_1RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6495_11 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0LE_1RC0RC_1LF0RA_1LD0LC_0RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0RE_1LC0LC_1RF0LA_1RD0RC_0LE1RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6495_12 : ~halts (TM_from_str "1RB0LA_0RC0RG_1LD0RE_0LE1LB_0RA1LF_0LD---_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LG_1RD0LE_0RE1RB_0LA1RF_0RD---_0LC1LG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6495_13 : ~halts (TM_from_str "1RB0LB_0LC---_0RE1RD_1RE0LE_0LF0RG_0RA1LF_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC---_0LE1LD_1LE0RE_0RF0LG_0LA1RF_1LC1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6495_14 : ~halts (TM_from_str "1RB0LB_0LC0RG_0RD1LC_0LE0LD_0RF1RA_1RD---_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_0LD1RC_0RE0RD_0LF1LA_1LD---_1LE1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6495_15 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RD0LD_0LE1RF_0RC1RA_1LC---_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_1LD0RD_0RE1LF_0LC1LA_1RC---_1LE1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6495_16 : ~halts (TM_from_str "1RB0LB_1LA1LC_0RG0RD_1LC1RE_1RF---_1RG0RA_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA1RC_0LG0LD_1RC1LE_1LF---_1LG0LA_0RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6495_17 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD1RC_0RE0RG_1LF1RF_1LA---_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD1LC_0LE0LG_1RF1LF_1RA---_1RB0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6495_18 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD1RC_0RE0RG_1LF1RF_1LA---_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD1LC_0LE0LG_1RF1LF_1RA---_1RB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6495_19 : ~halts (TM_from_str "1RB0LB_1RC1RE_0RD0LD_1LE1LA_0LF1RA_1LG0RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LE_0LD0RD_1RE1RA_0RF1LA_1RG0LC_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6495_20 : ~halts (TM_from_str "1RB0LC_0RC1RD_1LA0LF_0RE1LC_1RC1RD_0LG1LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LD_1RA0RF_0LE1RC_1LC1LD_0RG1RA_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6495_21 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD1LA_0RE---_1RA1RF_1LC0RA_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD1RA_0LE---_1LA1LF_1RC0LA_1LC1RB") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6495_22 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LA0LB_0RG0RE_---1RF_1RG---_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_1RA0RB_0LG0LE_---1LF_1LG---_1LC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6495_23 : ~halts (TM_from_str "1RB0LC_1LC---_0LD1LC_0RE1LC_0RF1RE_1RA1RG_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_0RD1RC_0LE1RC_0LF1LE_1LA1LG_1RE0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6495_24 : ~halts (TM_from_str "1RB0LC_1RC---_1LD1LC_0RE1RA_1LG0RF_1RA1RE_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD1RC_0LE1LA_1RG0LF_1LA1LE_0LF1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
