(* CTL7D_766.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 766) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_766_00 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD0LG_0LE0LC_1RA1LD_0RA---_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD0RG_0RE0RC_1LA1RD_0LA---_1LD0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_766_01 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD0RA_0LE1LE_1RC1LA_1LE1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_1RD0LA_0RE1RE_1LC1RA_1RE1LB_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_766_02 : ~halts (TM_from_str "1RB0RG_0RC1RF_1RD0LC_0LE1LB_1LC1LE_---1RA_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_1LD0RC_0RE1RB_1RC1RE_---1LA_0LE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_766_03 : ~halts (TM_from_str "1RB0RG_0RC1RF_1RD0LD_1LC0LE_1LB1RE_0LA0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_1LD0RD_1RC0RE_1RB1LE_0RA0RA_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_766_04 : ~halts (TM_from_str "1RB0RG_0RC1RF_1RD0LD_1LC0LE_1LB1RE_0LA0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_1LD0RD_1RC0RE_1RB1LE_0RA0RB_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_766_05 : ~halts (TM_from_str "1RB0RG_0RC1RF_1RD0LD_1LC0LE_1LB1RE_0LE0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_1LD0RD_1RC0RE_1RB1LE_0RE0RA_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_766_06 : ~halts (TM_from_str "1RB0RG_0RC1RF_1RD0LD_1LC0LE_1LB1RE_1LB0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_1LD0RD_1RC0RE_1RB1LE_1RB0RA_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_766_07 : ~halts (TM_from_str "1RB0RG_0RC1RF_1RD0LD_1LC0LE_1LB1RF_0LA0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_1LD0RD_1RC0RE_1RB1LF_0RA0RE_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_766_08 : ~halts (TM_from_str "1RB0RG_0RC1RF_1RD0LD_1LC0LE_1LB1RF_1LE0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_1LD0RD_1RC0RE_1RB1LF_1RE0RA_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_766_09 : ~halts (TM_from_str "1RB0RG_0RC1RF_1RD0LE_1LC1LB_1LC0LF_1LB0LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LF_1LD0RE_1RC1RB_1RC0RF_1RB0RA_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_766_10 : ~halts (TM_from_str "1RB0RG_0RC1RG_0LD---_1LE0LF_0RG0LF_1RE1LD_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LG_0RD---_1RE0RF_0LG0RF_1LE1RD_1LD1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_766_11 : ~halts (TM_from_str "1RB0RG_0RC1RG_0LD---_1LE0LF_0RG1RF_1RE1LD_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LG_0RD---_1RE0RF_0LG1LF_1LE1RD_1LD1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_766_12 : ~halts (TM_from_str "1RB0RG_0RC1RG_1LD0LC_0LE0LF_0RF1LE_1RA0LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LG_1RD0RC_0RE0RF_0LF1RE_1LA0RC_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_766_13 : ~halts (TM_from_str "1RB0RG_0RC1RG_1LD1RB_0LE0LC_1LB1LF_0LA---_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LG_1RD1LB_0RE0RC_1RB1RF_0RA---_0LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_766_14 : ~halts (TM_from_str "1RB0RG_1LB0LC_0LD1RB_1RE1LA_0RF0LA_1RA---_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB0RC_0RD1LB_1LE1RA_0LF0RA_1LA---_0LD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_766_15 : ~halts (TM_from_str "1RB0RG_1LB0LC_1LD0LA_1LE1LA_0LF0LC_1RG---_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB0RC_1RD0RA_1RE1RA_0RF0RC_1LG---_1LA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_766_16 : ~halts (TM_from_str "1RB0RG_1LB0LC_1RD0RF_1LE0RA_1LF0LF_1RC0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB0RC_1LD0LF_1RE0LA_1RF0RF_1LC0RE_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_766_17 : ~halts (TM_from_str "1RB0RG_1LB0RC_1LD0LC_1RE0LC_1RF0RD_1LC0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB0LC_1RD0RC_1LE0RC_1LF0LD_1RC0LA_1LF---") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_766_18 : ~halts (TM_from_str "1RB0RG_1LB0RC_1LG1RD_1LE1LF_0LA1LD_---0LG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB0LC_1RG1LD_1RE1RF_0RA1RD_---0RG_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_766_19 : ~halts (TM_from_str "1RB0RG_1LB1RC_---1LD_1LG0LE_1RF0LD_1LE0RA_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB1LC_---1RD_1RG0RE_1LF0RD_1RE0LA_1RE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_766_20 : ~halts (TM_from_str "1RB0RG_1LB1RC_0LD1RD_1LE0RA_0LA0LF_0LA0RC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB1LC_0RD1LD_1RE0LA_0RA0RF_0RA0LC_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_766_21 : ~halts (TM_from_str "1RB0RG_1LB1RC_1RA0LD_1LF1LE_1LA0LD_0LC0RE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB1LC_1LA0RD_1RF1RE_1RA0RD_0RC0LE_0LA---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_766_22 : ~halts (TM_from_str "1RB0RG_1LB1RC_1RE1LD_0LC1LC_0RA1RF_---1RA_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB1LC_1LE1RD_0RC1RC_0LA1LF_---1LA_1RC0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_766_23 : ~halts (TM_from_str "1RB0RG_1LC---_0LA0LD_1RE0LE_0RF1LA_1LC1RE_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0RA0RD_1LE0RE_0LF1RA_1RC1LE_0RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_766_24 : ~halts (TM_from_str "1RB0RG_1LC---_0LD0LC_0LE1LF_1RE0RA_0LA1LF_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0RD0RC_0RE1RF_1LE0LA_0RA1RF_0LC1LG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
