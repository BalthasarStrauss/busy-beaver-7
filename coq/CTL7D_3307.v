(* CTL7D_3307.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3307) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3307_00 : ~halts (TM_from_str "1RB0RA_1LC0RD_1LA0LC_1LE0RG_1RF0LB_1RB0RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LD_1RA0RC_1RE0LG_1LF0RB_1LB0LE_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3307_01 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RE0LD_0LC0LA_1RA0RF_1LE0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_1LE0RD_0RC0RA_1LA0LF_1RE0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3307_02 : ~halts (TM_from_str "1RB0RA_1LC1LB_1LG0RD_1RA1RE_1LF1RD_0LD0LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RB_1RG0LD_1LA1LE_1RF1LD_0RD0RF_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3307_03 : ~halts (TM_from_str "1RB0RA_1RC0LF_1LD1RE_1RG0LC_1LF0RF_---1LG_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RF_1RD1LE_1LG0RC_1RF0LF_---1RG_0RA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3307_04 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD0LD_0RE0LC_1LC0LF_1RA0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LF_1RD0RD_0LE0RC_1RC0RF_1LA0LG_0LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3307_05 : ~halts (TM_from_str "1RB0RA_1RC1LB_0RD1RG_1RE1RF_1LF1LE_1RA0LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1RB_0LD1LG_1LE1LF_1RF1RE_1LA0RE_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3307_06 : ~halts (TM_from_str "1RB0RA_1RC1RD_1LB1RA_0RF0LE_0LC1LD_1RB0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LD_1RB1LA_0LF0RE_0RC1RD_1LB0LG_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3307_07 : ~halts (TM_from_str "1RB0RA_1RC1RE_1RD0RG_0LE1LF_1RA1LF_1LD0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LE_1LD0LG_0RE1RF_1LA1RF_1RD0RD_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3307_08 : ~halts (TM_from_str "1RB0RA_1RC1RG_1RD0RB_1LE0LF_1RC0LD_0LA1LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LG_1LD0LB_1RE0RF_1LC0RD_0RA1RD_0LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3307_09 : ~halts (TM_from_str "1RB0RB_0LB1RC_1RD---_1LE0RG_1RA0LF_0RD0LE_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RB1LC_1LD---_1RE0LG_1LA0RF_0LD0RE_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3307_10 : ~halts (TM_from_str "1RB0RB_0LC0LA_0RF1LD_1LE1RF_0LB1LE_1RA0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RA_0LF1RD_1RE1LF_0RB1RE_1LA0LG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3307_11 : ~halts (TM_from_str "1RB0RB_0LC1RE_0LD1LC_1RE0LE_1RF1LG_1LC1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LE_0RD1RC_1LE0RE_1LF1RG_1RC1RA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3307_12 : ~halts (TM_from_str "1RB0RB_0RC1RD_1RD1LC_1RE1LF_1LC1LA_---0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LD_1LD1RC_1LE1RF_1RC1RA_---0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3307_13 : ~halts (TM_from_str "1RB0RB_0RC1RF_1LD0LC_1LE0RF_0RA1LA_0RG0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LF_1RD0RC_1RE0LF_0LA1RA_0LG0RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3307_14 : ~halts (TM_from_str "1RB0RB_1LA1LC_0LD0LA_1RE0LE_0RF1LG_1LA1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RA1RC_0RD0RA_1LE0RE_0LF1RG_1RA1LE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3307_15 : ~halts (TM_from_str "1RB0RB_1LA1LC_0LD1LC_1RE0LE_0RF1LG_1LA1RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RA1RC_0RD1RC_1LE0RE_0LF1RG_1RA1LE_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3307_16 : ~halts (TM_from_str "1RB0RB_1LC---_0LA1RD_0RG1LE_---0LF_1RD0LD_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC---_0RA1LD_0LG1RE_---0RF_1LD0RD_1RC1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3307_17 : ~halts (TM_from_str "1RB0RB_1LC0RE_0LA1LD_1LA1LE_1LD0LF_1RA0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_0RA1RD_1RA1RE_1RD0RF_1LA0RG_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3307_18 : ~halts (TM_from_str "1RB0RB_1LC0RE_1RA1LD_1LE1LG_1RA1LF_0RG---_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LE_1LA1RD_1RE1RG_1LA1RF_0LG---_1RD0RC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3307_19 : ~halts (TM_from_str "1RB0RB_1LC1LD_0RD1LB_1RF0RE_1RC0LF_0RG0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RD_0LD1RB_1LF0LE_1LC0RF_0LG0RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3307_20 : ~halts (TM_from_str "1RB0RB_1LC1LF_0LA0LD_1RE0LE_0RB0LG_0RF1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RF_0RA0RD_1LE0RE_0LB0RG_0LF1LE_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3307_21 : ~halts (TM_from_str "1RB0RB_1LC1LF_0LA1RD_0RB1LE_---1RB_0RC0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RF_0RA1LD_0LB1RE_---1LB_0LC0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3307_22 : ~halts (TM_from_str "1RB0RB_1LC1RA_0RG0LD_1LE1LF_0RB0LB_1LD0LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_0LG0RD_1RE1RF_0LB0RB_1RD0RC_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3307_23 : ~halts (TM_from_str "1RB0RB_1LC1RA_1RB0LD_0LE1LE_0RF0LC_1RA1LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1LB0RD_0RE1RE_0LF0RC_1LA1RG_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3307_24 : ~halts (TM_from_str "1RB0RB_1LC1RF_1LD0LC_0LE0LG_1RF0RC_1RA1LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LF_1RD0RC_0RE0RG_1LF0LC_1LA1RF_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
