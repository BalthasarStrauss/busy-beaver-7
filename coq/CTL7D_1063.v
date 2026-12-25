(* CTL7D_1063.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1063) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1063_00 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LA0RB_1LE0LA_1RD1LF_1RG0LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_0RA0LB_1RE0RA_1LD1RF_1LG0RE_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1063_01 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LA0RF_---1LE_1LC1LA_0RE0LE_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_0RA0LF_---1RE_1RC1RA_0LE0RE_1RB1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1063_02 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LA0RF_---1LE_1LC1LA_0RE0LE_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_0RA0LF_---1RE_1RC1RA_0LE0RE_1LF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1063_03 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LA0RF_---1LE_1LC1LA_0RE0LE_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_0RA0LF_---1RE_1RC1RA_0LE0RE_1LF0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1063_04 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LA1RA_1LE0LE_0LF0LD_1RF0RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_0RA1LA_1RE0RE_0RF0RD_1LF0LB_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1063_05 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LA1RE_---1RE_1RB1LF_1LG0RE_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_0RA1LE_---1LE_1LB1RF_1RG0LE_1RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1063_06 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LC1LA_1RE0LF_---0RD_1RA1LF_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_0RC1RA_1LE0RF_---0LD_1LA1RF_0RG0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1063_07 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LD0LF_1RE0LA_0LB0RF_1RA1RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_0RD0RF_1LE0RA_0RB0LF_1LA1LD_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1063_08 : ~halts (TM_from_str "1RB1LD_1RC1RG_0RD0LC_1LE---_0LF0RA_0RA1LC_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_0LD0RC_1RE---_0RF0LA_0LA1RC_1LE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1063_09 : ~halts (TM_from_str "1RB1LD_1RC1RG_0RD0RA_1RE0LE_1LD0LF_1LC0RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_0LD0LA_1LE0RE_1RD0RF_1RC0LA_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1063_10 : ~halts (TM_from_str "1RB1LD_1RC1RG_0RD0RA_1RE0LE_1LD0LF_1LC0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_0LD0LA_1LE0RE_1RD0RF_1RC0LA_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1063_11 : ~halts (TM_from_str "1RB1LD_1RC1RG_0RD0RA_1RE0LE_1LD0LF_1LC0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_0LD0LA_1LE0RE_1RD0RF_1RC0LA_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1063_12 : ~halts (TM_from_str "1RB1LD_1RC1RG_0RD0RA_1RE0LE_1LD0LF_1LC0RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_0LD0LA_1LE0RE_1RD0RF_1RC0LA_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1063_13 : ~halts (TM_from_str "1RB1LD_1RC1RG_0RD0RA_1RE0LE_1LD0LF_1LC1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_0LD0LA_1LE0RE_1RD0RF_1RC1LG_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1063_14 : ~halts (TM_from_str "1RB1LD_1RC1RG_0RD1RA_1LE0RF_1LC0RA_0LA0LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_0LD1LA_1RE0LF_1RC0LA_0RA0RF_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1063_15 : ~halts (TM_from_str "1RB1LD_1RC1RG_0RD1RA_1LE0RF_1LC1LE_0LA0LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_0LD1LA_1RE0LF_1RC1RE_0RA0RF_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1063_16 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA---_1LF1LE_1RF0LD_1RB0RE_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1RA---_1RF1RE_1LF0RD_1LB0LE_1LE0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1063_17 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA0RF_0LA1LE_0RC1LA_1RG1LD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1RA0LF_0RA1RE_0LC1RA_1LG1RD_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1063_18 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA0RG_1RA1RE_1LF0LF_0LA0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1RA0LG_1LA1LE_1RF0RF_0RA0RE_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1063_19 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA1LC_0LC1LE_1LF0LA_1RB---_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1RA1RC_0RC1RE_1RF0RA_1LB---_0LB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1063_20 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LA1LG_1LC0RE_0LG0RF_---0RE_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1RA1RG_1RC0LE_0RG0LF_---0LE_0RD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1063_21 : ~halts (TM_from_str "1RB1LD_1RC1RG_1LD0RD_1RF0LE_1RC1LE_---0RG_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1RD0LD_1LF0RE_1LC1RE_---0LG_0LE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1063_22 : ~halts (TM_from_str "1RB1LD_1RC1RG_1RD---_1RE0LF_1LA0RA_0LB0LD_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1LD---_1LE0RF_1RA0LA_0RB0RD_1RA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1063_23 : ~halts (TM_from_str "1RB1LD_1RC1RG_1RD---_1RE0LF_1LA0RA_1LA0LD_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1LD---_1LE0RF_1RA0LA_1RA0RD_1LE0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1063_24 : ~halts (TM_from_str "1RB1LD_1RC1RG_1RD---_1RE0LF_1LA0RA_1LA0LD_1RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1LD---_1LE0RF_1RA0LA_1RA0RD_1LE1RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
