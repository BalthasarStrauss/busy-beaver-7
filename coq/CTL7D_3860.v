(* CTL7D_3860.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3860) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3860_00 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LC0RD_---1LE_1LA0LA_1LF0RG_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RC0LD_---1RE_1RA0RA_1RF0LG_0RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3860_01 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD---_0LA1LA_1LA0LA_1LF0RG_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD---_0RA1RA_1RA0RA_1RF0LG_0RB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3860_02 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD---_1LA1RD_1LD1LE_0RA1RG_0RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD---_1RA1LD_1RD1RE_0LA1LG_0LF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3860_03 : ~halts (TM_from_str "1RB0LE_1RC1RG_0LD0RB_---1LE_1LA0LF_0LE1LG_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_0RD0LB_---1RE_1RA0RF_0RE1RG_0RC0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3860_04 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD1LG_---1LE_0LF0RF_1RA0LB_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD1RG_---1RE_0RF0LF_1LA0RB_0RC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3860_05 : ~halts (TM_from_str "1RB0LF_0LB1RC_1RD0LA_1RE0RA_1LF0RG_1LC0LC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RB1LC_1LD0RA_1LE0LA_1RF0LG_1RC0RC_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3860_06 : ~halts (TM_from_str "1RB0LF_0LC0LA_1RE1RD_0RC0RE_1LA0LG_1RG0LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RA_1LE1LD_0LC0LE_1RA0RG_1LG0RA_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3860_07 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LA1LD_0LE1LC_0RB1LF_1RA1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RA1RD_0RE1RC_0LB1RF_1LA1RG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3860_08 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LA1RD_1RE0RG_1LF1LC_1LA0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RA1LD_1LE0LG_1RF1RC_1RA0RA_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3860_09 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LD1RC_1RF1LE_1RC0LD_1LA1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RD1LC_1LF1RE_1LC0RD_1RA1RG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3860_10 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LE0RD_1RC1LF_1RA0LB_1LG1RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RE0LD_1LC1RF_1LA0RB_1RG1LE_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3860_11 : ~halts (TM_from_str "1RB0LF_0LC0RA_1RD0RC_0RE0RG_1LF1LB_1LA0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1LD0LC_0LE0LG_1RF1RB_1RA0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3860_12 : ~halts (TM_from_str "1RB0LF_0LC0RD_---0RD_1RE1LA_1RF1RF_1LG0LB_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_---0LD_1LE1RA_1LF1LF_1RG0RB_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3860_13 : ~halts (TM_from_str "1RB0LF_0LC0RD_1LA0RB_0RE1RG_1LB1RA_1LC1LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_1RA0LB_0LE1LG_1RB1LA_1RC1RB_1LB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3860_14 : ~halts (TM_from_str "1RB0LF_0LC1LC_1LD1LC_1RE0RA_---0RF_0LG0RC_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RC_1RD1RC_1LE0LA_---0LF_0RG0LC_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3860_15 : ~halts (TM_from_str "1RB0LF_0LC1LD_1LA0RB_1LC0RE_1RD1LE_1LC0LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RD_1RA0LB_1RC0LE_1LD1RE_1RC0RG_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3860_16 : ~halts (TM_from_str "1RB0LF_0LC1LD_1LC1LA_---1RE_1RA0RE_1LG0RB_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RD_1RC1RA_---1LE_1LA0LE_1RG0LB_1RF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3860_17 : ~halts (TM_from_str "1RB0LF_0LC1RB_---0RD_1RE1LF_1RF1RF_1LG0LB_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LB_---0LD_1LE1RF_1LF1LF_1RG0RB_1RA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3860_18 : ~halts (TM_from_str "1RB0LF_0LC1RD_1LF1LA_0RE1RG_0LE0RC_1LA0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LD_1RF1RA_0LE1LG_0RE0LC_1RA0RC_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3860_19 : ~halts (TM_from_str "1RB0LF_0RC0LA_1LC1LD_1RE0LF_---0RB_0RD1LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RA_1RC1RD_1LE0RF_---0LB_0LD1RG_0RA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3860_20 : ~halts (TM_from_str "1RB0LF_0RC0LC_1LD0RA_1LE---_1LB0LA_0LG1LA_1RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RC_1RD0LA_1RE---_1RB0RA_0RG1RA_1LD1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3860_21 : ~halts (TM_from_str "1RB0LF_0RC0LD_1LA1RC_1RE1LD_0RB1LF_0LG1LB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RD_1RA1LC_1LE1RD_0LB1RF_0RG1RB_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3860_22 : ~halts (TM_from_str "1RB0LF_0RC0LG_0RD0RF_1LD0LE_0LA1RF_1RA0RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RG_0LD0LF_1RD0RE_0RA1LF_1LA0LB_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3860_23 : ~halts (TM_from_str "1RB0LF_0RC0RF_1LD1RA_1RD1LE_1LA1LC_1RG0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LF_1RD1LA_1LD1RE_1RA1RC_1LG0RE_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3860_24 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD1RB_0RE0RG_1LF---_1LA0LA_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0RD1LB_0LE0LG_1RF---_1RA0RA_1LD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
