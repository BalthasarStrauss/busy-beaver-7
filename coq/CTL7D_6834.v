(* CTL7D_6834.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6834) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6834_00 : ~halts (TM_from_str "1RB0LD_1RC0LF_1LA1RC_1LG0LE_0LF0LB_1RF0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_1RA1LC_1RG0RE_0RF0RB_1LF0LA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6834_01 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA1RC_0LD0LE_0LF0LB_1RF0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA1LC_0RD0RE_0RF0RB_1LF0LA_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6834_02 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LD1RG_0LE1LA_0LF0RF_1RG---_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RG_1RD1LG_0RE1RA_0RF0LF_1LG---_0LC1LB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6834_03 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LD1RG_1LE1LA_0LF0RC_1RD---_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RG_1RD1LG_1RE1RA_0RF0LC_1LD---_0LC1LB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6834_04 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD0RB_1LE0RF_1LB0LE_1LA0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_0LD0LB_1RE0LF_1RB0RE_1RA0LG_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6834_05 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RG_1LF0LE_0RD---_1LC0LG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LG_1RF0RE_0LD---_1RC0RG_0LB0RE") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6834_06 : ~halts (TM_from_str "1RB0LD_1RC0RE_0LA1RA_1LC0RD_1RF1RF_1RD0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_0RA1LA_1RC0LD_1LF1LF_1LD0LG_1RF---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6834_07 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA1RA_0LA0LE_0LF0RE_1LD1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA1LA_0RA0RE_0RF0LE_1RD1LA_1LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6834_08 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LC1RD_1LB0RE_1RD1RC_0LG1LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RF_1RC1LD_1RB0LE_1LD1LC_0RG1RD_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6834_09 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA1RF_0LD1LE_1LB0LE_1LA0RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RG_1RA1LF_0RD1RE_1RB0RE_1RA0LC_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6834_10 : ~halts (TM_from_str "1RB0LD_1RC1RB_0RD0RB_1LE1RE_1LA1LF_---1LG_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_0LD0LB_1RE1LE_1RA1RF_---1RG_0RA1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6834_11 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD0RF_0LE0LA_0LB0RC_1RG---_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD0LF_0RE0RA_0RB0LC_1LG---_0LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6834_12 : ~halts (TM_from_str "1RB0LD_1RC1RG_1LA0RE_0LE1RD_0LA0LF_1RA0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1RA0LE_0RE1LD_0RA0RF_1LA0LB_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6834_13 : ~halts (TM_from_str "1RB0LD_1RC1RG_1RD1RF_1LA1LE_0RA0RF_1RA1RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LG_1LD1LF_1RA1RE_0LA0LF_1LA1LC_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6834_14 : ~halts (TM_from_str "1RB0LE_0LC0LD_1RA1LA_0RF0LC_1RD1LC_0RF1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0RD_1LA1RA_0LF0RC_1LD1RC_0LF1LG_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6834_15 : ~halts (TM_from_str "1RB0LE_0LC0LG_1LD1LC_1RE0LB_0RF1RE_1RA1RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0RG_1RD1RC_1LE0RB_0LF1LE_1LA1LA_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6834_16 : ~halts (TM_from_str "1RB0LE_0LC1LA_1RC0RD_1LB1RD_1LF0LC_0RE1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RA_1LC0LD_1RB1LD_1RF0RC_0LE1RG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6834_17 : ~halts (TM_from_str "1RB0LE_0LC1LE_0LD1LC_0RA1RB_0RF1RE_1RG1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RE_0RD1RC_0LA1LB_0LF1LE_1LG1LA_0LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6834_18 : ~halts (TM_from_str "1RB0LE_0LC1LE_0RD1LC_1RB1LB_0RF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RE_0LD1RC_1LB1RB_0LF1LE_1LG1LA_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6834_19 : ~halts (TM_from_str "1RB0LE_0LC1LE_1RF1LD_1LA0LD_---1LB_1RF0RG_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RE_1LF1RD_1RA0RD_---1RB_1LF0LG_1LB0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6834_20 : ~halts (TM_from_str "1RB0LE_0LC1RE_0LD1LC_0RA1RB_0RF1RE_1RG1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LE_0RD1RC_0LA1LB_0LF1LE_1LG1LA_0LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6834_21 : ~halts (TM_from_str "1RB0LE_0RC---_1LC0RD_1RG1RA_1RG0LF_1LE0LG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RC0LD_1LG1LA_1LG0RF_1RE0RG_1LF0RD") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6834_22 : ~halts (TM_from_str "1RB0LE_0RC0LF_1RD0RC_1LE0RB_1RF1LD_1LA0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RF_1LD0LC_1RE0LB_1LF1RD_1RA0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6834_23 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA---_0RE1RC_1RF0LG_0LG1RD_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA---_0LE1LC_1LF0RG_0RG1LD_1RA1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6834_24 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA1LF_0RE1RG_1RF0LC_0LC1RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA1RF_0LE1LG_1LF0RC_0RC1LD_1RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
