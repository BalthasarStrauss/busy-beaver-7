(* CTL7D_6610.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6610) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6610_00 : ~halts (TM_from_str "1RB0RF_1LC0LD_0RA0RB_1LE1RG_0LB0LD_1RD1LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RD_0LA0LB_1RE1LG_0RB0RD_1LD1RE_0LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6610_01 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RB0RD_1RG0LE_1LF0LC_1RE0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1LB0LD_1LG0RE_1RF0RC_1LE0RE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6610_02 : ~halts (TM_from_str "1RB0RF_1LC0RB_1RG0LD_1RE0LC_1LF---_1RE1LA_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_1LG0RD_1LE0RC_1RF---_1LE1RA_1RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6610_03 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0LD_1LE0LD_1RA1LG_1RE1LF_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD0RD_1RE0RD_1LA1RG_1LE1RF_1LF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6610_04 : ~halts (TM_from_str "1RB0RF_1RC0LC_1RD0RD_1LE1RA_1LB0LB_1RG1RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RC_1LD0LD_1RE1LA_1RB0RB_1LG1LB_---0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6610_05 : ~halts (TM_from_str "1RB0RG_1LC0LB_1RA1LD_0LE1RE_1RF0LB_0RA---_1RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RB_1LA1RD_0RE1LE_1LF0RB_0LA---_1LF1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6610_06 : ~halts (TM_from_str "1RB0RG_1LC1RA_---1LD_1RC0LE_1LF1LG_0RB0LA_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_---1RD_1LC0RE_1RF1RG_0LB0RA_0RE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6610_07 : ~halts (TM_from_str "1RB0RG_1LC1RD_0LE1RD_0RF1LE_1LA0LB_1RE0RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_0RE1LD_0LF1RE_1RA0RB_1LE0LA_---0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6610_08 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RD0LB_1LE1RD_0RA0RF_1LC1RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LD0RB_1RE1LD_0LA0LF_1RC1LE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6610_09 : ~halts (TM_from_str "1RB1LA_0RC0RA_1LD1RG_0LE0LE_1LF1LC_1LA0LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LA_1RD1LG_0RE0RE_1RF1RC_1RA0RC_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6610_10 : ~halts (TM_from_str "1RB1LA_0RC1LE_0LD---_0RE0LF_1LF0RG_0LA0LD_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_0RD---_0LE0RF_1RF0LG_0RA0RD_1LE1LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6610_11 : ~halts (TM_from_str "1RB1LB_0RC1LD_1LA1RE_0LC1LB_0LG1RF_0RE0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RD_1RA1LE_0RC1RB_0RG1LF_0LE0LA_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6610_12 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD1RB_1LE0RE_1RC0LF_0LG---_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD1LB_1RE0LE_1LC0RF_0RG---_1RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6610_13 : ~halts (TM_from_str "1RB1LC_1LA0LF_0RD0LF_1RF0RE_0LC0LF_1LE1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RF_0LD0RF_1LF0LE_0RC0RF_1RE1LG_0LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6610_14 : ~halts (TM_from_str "1RB1LC_1LC1LG_1RD1LB_---0RE_1RF0RA_1RB0LC_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RG_1LD1RB_---0LE_1LF0LA_1LB0RC_0RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6610_15 : ~halts (TM_from_str "1RB1LC_1RC1RD_1RD0RG_1RE0RB_1LF0LF_0LA1LE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LD_1LD0LG_1LE0LB_1RF0RF_0RA1RE_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6610_16 : ~halts (TM_from_str "1RB1LD_1LC0LA_0RD1RD_---0LE_1LG0RF_1LB0RE_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RA_0LD1LD_---0RE_1RG0LF_1RB0LE_1LF0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6610_17 : ~halts (TM_from_str "1RB1LD_1RC---_1LA1RE_0LA0LE_0LF0RG_0RB1LC_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RA1LE_0RA0RE_0RF0LG_0LB1RC_1LC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6610_18 : ~halts (TM_from_str "1RB1LE_0RC0LA_1LD0RG_0LA0LC_1LF0LE_1RD1RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RA_1RD0LG_0RA0RC_1RF0RE_1LD1LB_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6610_19 : ~halts (TM_from_str "1RB1LE_1LC0LG_1RD1LB_---1RA_1RD0RF_0LC0RA_1LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RG_1LD1RB_---1LA_1LD0LF_0RC0LA_1RF1LF") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6610_20 : ~halts (TM_from_str "1RB1LF_0LC1RE_0RA1LD_1LA1LD_1RC0RB_1LG0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LE_0LA1RD_1RA1RD_1LC0LB_1RG0RA_---1RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6610_21 : ~halts (TM_from_str "1RB1LG_1LB0LC_1LD0RE_1RE0LD_1LF0RC_0RF0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RB0RC_1RD0LE_1LE0RD_1RF0LC_0LF0RA_---0LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6610_22 : ~halts (TM_from_str "1RB1LG_1LB1RC_0RB1RD_0RE0LA_1LF0RF_1LC---_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RB1LC_0LB1LD_0LE0RA_1RF0LF_1RC---_1RC0RF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6610_23 : ~halts (TM_from_str "1RB1LG_1LC0LA_0RC0LD_1LE0RF_1RF0LE_1LB0RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_0LC0RD_1RE0LF_1LF0RE_1RB0LD_---1RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6610_24 : ~halts (TM_from_str "1RB1LG_1LC0RE_0RA1LD_1LA0RF_0LB1RC_0RE1RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_0LA1RD_1RA0LF_0RB1LC_0LE1LD_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
