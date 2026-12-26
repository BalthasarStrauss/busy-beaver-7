(* CTL7D_2081.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2081) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2081_00 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD1RA_1RE0LD_1LF1RC_1LB1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_1RD1LA_1LE0RD_1RF1LC_1RB1RF_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2081_01 : ~halts (TM_from_str "1RB1LG_0RC1RB_1RD1RA_0RE0LG_1LF---_0RD1LA_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_1LD1LA_0LE0RG_1RF---_0LD1RA_0RA1RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2081_02 : ~halts (TM_from_str "1RB1LG_0RC1RC_1LD1RA_1RE1LF_---0LB_1LA0LB_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LC_1RD1LA_1LE1RF_---0RB_1RA0RB_0RD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2081_03 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LA0LE_1LE0LF_1RF1LC_1RE0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LD_1RA0RE_1RE0RF_1LF1RC_1LE0LA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2081_04 : ~halts (TM_from_str "1RB1LG_0RC1RF_1LD1RB_1LE1LA_---0LA_1RA0RC_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_1RD1LB_1RE1RA_---0RA_1LA0LC_0RA1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2081_05 : ~halts (TM_from_str "1RB1LG_1LC---_1RF1LD_1RE0LA_0LC0RC_0RB1RD_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_1LF1RD_1LE0RA_0RC0LC_0LB1LD_1LC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2081_06 : ~halts (TM_from_str "1RB1LG_1LC0LA_---1RD_1RE1LD_1RF1LF_1RG0LF_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_---1LD_1LE1RD_1LF1RF_1LG0RF_1LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2081_07 : ~halts (TM_from_str "1RB1LG_1LC0RD_0RA1LD_0LE1LF_1RF0LG_0RB---_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_0LA1RD_0RE1RF_1LF0RG_0LB---_0RC1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2081_08 : ~halts (TM_from_str "1RB1LG_1LC0RF_1LE1LD_1LB1LA_1LA0LB_0RC0RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_1RE1RD_1RB1RA_1RA0RB_0LC0LD_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2081_09 : ~halts (TM_from_str "1RB1LG_1LC1LB_---0LD_1RE0LA_0RF1RF_1LA1RE_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RB_---0RD_1LE0RA_0LF1LF_1RA1LE_0RG1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2081_10 : ~halts (TM_from_str "1RB1LG_1LC1LG_1RD0RD_1RE1LD_1LF1RC_1LA0LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RG_1LD0LD_1LE1RD_1RF1LC_1RA0RF_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2081_11 : ~halts (TM_from_str "1RB1LG_1LC1RF_---1LD_1RC0LE_1LA1RB_1LF0RE_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_---1RD_1LC0RE_1RA1LB_1RF0LE_0LD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2081_12 : ~halts (TM_from_str "1RB1LG_1LC1RG_1RD1LB_0RF1RE_1RE0LF_1RA1RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LG_1LD1RB_0LF1LE_1LE0RF_1LA1LD_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2081_13 : ~halts (TM_from_str "1RB1LG_1RC---_0RD1LF_1RE0LG_1RF0RG_1LC1RA_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC---_0LD1RF_1LE0RG_1LF0LG_1RC1LA_1RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2081_14 : ~halts (TM_from_str "1RB1LG_1RC0LA_1RD0RF_1LE1RE_1RF0LE_1LB1RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RA_1LD0LF_1RE1LE_1LF0RE_1RB1LD_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2081_15 : ~halts (TM_from_str "1RB1LG_1RC0LB_1LD0RF_1LA0LE_1LB0RC_1RC0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RB_1RD0LF_1RA0RE_1RB0LC_1LC0LE_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2081_16 : ~halts (TM_from_str "1RB1LG_1RC0LF_1LD0RA_1RC0LE_0LA1LD_---0RD_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RF_1RD0LA_1LC0RE_0RA1RD_---0LD_0RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2081_17 : ~halts (TM_from_str "1RB1LG_1RC0RE_0RD---_1RE1RB_0LF1LG_0LA1LD_0LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LE_0LD---_1LE1LB_0RF1RG_0RA1RD_0RB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2081_18 : ~halts (TM_from_str "1RB1LG_1RC1LA_1LC1RD_---0RE_1RF0RG_1LB1RC_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_1RC1LD_---0LE_1LF0LG_1RB1LC_0RA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2081_19 : ~halts (TM_from_str "1RB1LG_1RC1LA_1LD0RF_0LE0LE_1LB0LD_1LB1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RA_1RD0LF_0RE0RE_1RB0RD_1RB1LF_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2081_20 : ~halts (TM_from_str "1RB1LG_1RC1LC_0RD0LB_1RE0LA_0LF1LA_---1LE_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RC_0LD0RB_1LE0RA_0RF1RA_---1RE_0RA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2081_21 : ~halts (TM_from_str "1RB1LG_1RC1LD_1LB0RD_0RF1LE_0RB0LB_1LF0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RD_1RB0LD_0LF1RE_0LB0RB_1RF0RA_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2081_22 : ~halts (TM_from_str "1RB1LG_1RC1LE_0RD0LG_1LA0RF_1LC1LE_1RG0LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RE_0LD0RG_1RA0LF_1RC1RE_1LG0RA_---1RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2081_23 : ~halts (TM_from_str "1RB1LG_1RC1RB_0LD0LE_1LA1RE_1LF0RA_0LB0LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LB_0RD0RE_1RA1LE_1RF0LA_0RB0RC_1RE---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2081_24 : ~halts (TM_from_str "1RB1LG_1RC1RB_0RD0LD_1RE1LA_1RF---_1LA0RA_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LB_0LD0RD_1LE1RA_1LF---_1RA0LA_0LC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
