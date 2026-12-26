(* CTL7D_1637.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1637) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1637_00 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD---_1RE1LA_1LF1LA_1LA1LE_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0RD---_1LE1RA_1RF1RA_1RA1RE_1LA0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1637_01 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD0LG_1LE0LA_---1LF_1LA0LC_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1RD0RG_1RE0RA_---1RF_1RA0RC_1LB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1637_02 : ~halts (TM_from_str "1RB0LF_0RC1LA_0RD1LC_1LE0LA_1LD1LA_1LC0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RA_0LD1RC_1RE0RA_1RD1RA_1RC0RG_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1637_03 : ~halts (TM_from_str "1RB0LF_0RC1LA_1RD0LE_1LE0RB_1RB0LD_1RA1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RA_1LD0RE_1RE0LB_1LB0RD_1LA1RG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1637_04 : ~halts (TM_from_str "1RB0LF_0RC1LA_1RD0RF_1RE0LD_1LA0RA_1RD0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RA_1LD0LF_1LE0RD_1RA0LA_1LD0LG_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1637_05 : ~halts (TM_from_str "1RB0LF_0RC1LB_1LD1RF_1LE0LE_1RB0LD_0RG0RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RB_1RD1LF_1RE0RE_1LB0RD_0LG0LA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1637_06 : ~halts (TM_from_str "1RB0LF_0RC1LB_1RD1RA_0RE1RC_1LF---_1LA0LG_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RB_1LD1LA_0LE1LC_1RF---_1RA0RG_0LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1637_07 : ~halts (TM_from_str "1RB0LF_0RC1LD_1LB0RD_1RE1LD_1LA1LG_0RE1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RD_1RB0LD_1LE1RD_1RA1RG_0LE1RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1637_08 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD1LE_1LB0RG_1RA0LC_0LG1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1LD1RE_1RB0LG_1LA0RC_0RG1RC_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1637_09 : ~halts (TM_from_str "1RB0LF_0RC1RG_0LD---_0RE1RD_1LF1RB_1LA0LA_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_0RD---_0LE1LD_1RF1LB_1RA0RA_1RG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1637_10 : ~halts (TM_from_str "1RB0LF_1LC---_1RD1LD_1RE0LC_1RA1RF_0RG0RC_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1LD1RD_1LE0RC_1LA1LF_0LG0LC_0RC0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1637_11 : ~halts (TM_from_str "1RB0LF_1LC0LB_1RD0LB_0RG1RE_1RF---_1RF0RC_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RB_1LD0RB_0LG1LE_1LF---_1LF0LC_1LA1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1637_12 : ~halts (TM_from_str "1RB0LF_1LC0LE_0LD1LC_1RA0LA_0RC0RE_0LG0RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RE_0RD1RC_1LA0RA_0LC0LE_0RG0LB_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1637_13 : ~halts (TM_from_str "1RB0LF_1LC0LE_0LE0LD_1LC0LF_0RA1RF_1RE1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RE_0RE0RD_1RC0RF_0LA1LF_1LE1LG_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1637_14 : ~halts (TM_from_str "1RB0LF_1LC0LE_0LE0LD_1LC1RG_0RA1RF_1RE1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RE_0RE0RD_1RC1LG_0LA1LF_1LE1LG_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1637_15 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RD1LB_0LC0RE_1LD1LC_1LA1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1LD1RB_0RC0LE_1RD1RC_1RA1RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1637_16 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RE0LD_1LE1LC_0RE1RA_---1LG_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1LE0RD_1RE1RC_0LE1LA_---1RG_0RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1637_17 : ~halts (TM_from_str "1RB0LF_1LC0RD_0LE1RB_0RB0RA_1LF---_1LG0LC_0LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0RE1LB_0LB0LA_1RF---_1RG0RC_0RA1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1637_18 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_0LB1RC_1LB0RF_0RE0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0RD_0RB1LC_1RB0LF_0LE0RG_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1637_19 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LA0LD_0LC---_0RA1RG_1LB0LC_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RA0RD_0RC---_0LA1LG_1RB0RC_0LF0RB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1637_20 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RD1LB_1LE1LD_1LF1RG_1RG---_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1LD1RB_1RE1RD_1RF1LG_1LG---_0LA0RB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1637_21 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RD1LA_1LE1RD_1LF0RE_0LG1LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RB_1LD1RA_1RE1LD_1RF0LE_0RG1RC_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1637_22 : ~halts (TM_from_str "1RB0LF_1LC1RA_0RA0LD_0LE1LD_0RC1RA_1RC1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_0LA0RD_0RE1RD_0LC1LA_1LC1RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1637_23 : ~halts (TM_from_str "1RB0LF_1LC1RA_1LD0LD_0LE0LC_1RE0RB_0RD1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_1RD0RD_0RE0RC_1LE0LB_0LD1RG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1637_24 : ~halts (TM_from_str "1RB0LF_1LC1RD_---1LA_0LE0RE_1LB1RE_0LG0LC_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_---1RA_0RE0LE_1RB1LE_0RG0RC_1LE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
