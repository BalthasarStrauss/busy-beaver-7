(* CTL7D_3275.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3275) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3275_00 : ~halts (TM_from_str "1RB1LC_1LA0LE_1RD1LF_1RA1RE_1RG0RC_0RA0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RE_1LD1RF_1LA1LE_1LG0LC_0LA0RA_---0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3275_01 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LA_1RA1LC_1RF1LE_---0RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RA_1LA1RC_1LF1RE_---0LG_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3275_02 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD0LA_1RA1RA_1RF1LE_---0RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_0RD0RA_1LA1LA_1LF1RE_---0LG_1LA0RG") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3275_03 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD1LG_0RE0LG_---1RB_0RC1LG_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD1RG_0LE0RG_---1LB_0LC1RG_1LE0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3275_04 : ~halts (TM_from_str "1RB1LC_1LA0RF_1RD0LG_0RE0LD_1LB0LC_---0RE_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1LD0RG_0LE0RD_1RB0RC_---0LE_1RF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3275_05 : ~halts (TM_from_str "1RB1LC_1LA1LE_1RD0LG_0RF1LB_0LC0RC_1LG0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RE_1LD0RG_0LF1RB_0RC0LC_1RG0LE_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3275_06 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LA_0RF0RE_0RG1RB_1LF1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RA_0LF0LE_0LG1LB_1RF1LD_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3275_07 : ~halts (TM_from_str "1RB1LC_1LA1RD_1RB0LA_1RE0RB_1RB0LF_1LA1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1LB0RA_1LE0LB_1LB0RF_1RA1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3275_08 : ~halts (TM_from_str "1RB1LC_1LC---_1RF0RD_1RC0LE_1LD0LD_1LE0RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC---_1LF0LD_1LC0RE_1RD0RD_1RE0LG_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3275_09 : ~halts (TM_from_str "1RB1LC_1LC0RA_1LD0LC_1RE0LB_1RF0RD_0RG0LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LA_1RD0RC_1LE0RB_1LF0LD_0LG0RD_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3275_10 : ~halts (TM_from_str "1RB1LC_1LC0RA_1RE1LD_1LC0LC_1LC1RF_---1RG_0LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LA_1LE1RD_1RC0RC_1RC1LF_---1LG_0RG0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3275_11 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LE0LD_1LA1LG_1RB0RF_1RB0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_0RE0RD_1RA1RG_1LB0LF_1LB0RC_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3275_12 : ~halts (TM_from_str "1RB1LC_1LC1RE_1LD0LC_1LA1LF_---0RF_1RA0RG_1RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LE_1RD0RC_1RA1RF_---0LF_1LA0LG_1LD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3275_13 : ~halts (TM_from_str "1RB1LC_1LC1RE_1RD0LC_1LA0LE_1RG1RF_0RA1RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LE_1LD0RC_1RA0RE_1LG1LF_0LA1LC_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3275_14 : ~halts (TM_from_str "1RB1LC_1LC1RF_1LD0LB_0RE1LF_1RB1LE_1LA0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LF_1RD0RB_0LE1RF_1LB1RE_1RA0RG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3275_15 : ~halts (TM_from_str "1RB1LC_1RC0RD_1LD1LE_1LA1RD_0LF0LA_---0LG_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LD_1RD1RE_1RA1LD_0RF0RA_---0RG_1RA1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3275_16 : ~halts (TM_from_str "1RB1LD_0LC---_1LA1RC_1RE0LF_0RD1LC_0LD1LG_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC---_1RA1LC_1LE0RF_0LD1RC_0RD1RG_1RE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3275_17 : ~halts (TM_from_str "1RB1LD_0RC---_1RD0RE_1RE0LG_1LF1RC_1LA0LF_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1LD0LE_1LE0RG_1RF1LC_1RA0RF_1LF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3275_18 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LA1RF_1RD1LE_0LA1RA_---0RG_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1RA1LF_1LD1RE_0RA1LA_---0LG_1LC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3275_19 : ~halts (TM_from_str "1RB1LD_0RC0LE_0RD0LA_1LE1LB_1LF0LG_1RA1LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RE_0LD0RA_1RE1RB_1RF0RG_1LA1RF_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3275_20 : ~halts (TM_from_str "1RB1LD_0RC0LG_1RD0RA_0RE0RF_1LF1RD_1LB0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RG_1LD0LA_0LE0LF_1RF1LD_1RB0RE_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3275_21 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LC0RA_1LA---_1LF1RB_1LG0RC_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_1RC0LA_1RA---_1RF1LB_1RG0LC_0RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3275_22 : ~halts (TM_from_str "1RB1LD_0RC0RG_1RD0LA_1RE1LF_1LF0RB_0LA1LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LG_1LD0RA_1LE1RF_1RF0LB_0RA1RD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3275_23 : ~halts (TM_from_str "1RB1LD_0RC1LC_1LA0LD_0LE0RE_1RF0LF_1RC1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RC_1RA0RD_0RE0LE_1LF0RF_1LC1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3275_24 : ~halts (TM_from_str "1RB1LD_0RC1RB_0RD1LD_1LE1LA_0LF1LG_1LC0RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LB_0LD1RD_1RE1RA_0RF1RG_1RC0LE_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
