(* CTL7D_1811.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1811) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1811_00 : ~halts (TM_from_str "1RB0LE_1LC0RG_0RA1RD_1RE1LD_0RF0LA_1RC0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_0LA1LD_1LE1RD_0LF0RA_1LC0RD_---0LF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1811_01 : ~halts (TM_from_str "1RB0LE_1LC1RA_1LD1LC_0LE0LG_1RF1LG_0RA0LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LA_1RD1RC_0RE0RG_1LF1RG_0LA0RC_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1811_02 : ~halts (TM_from_str "1RB0LE_1LC1RD_0LC1LA_1RA1LA_1RC1RF_0RG---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0RC1RA_1LA1RA_1LC1LF_0LG---_0LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1811_03 : ~halts (TM_from_str "1RB0LE_1LC1RF_0RA0LD_0LE1LD_1RC1LE_1RG1RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_0LA0RD_0RE1RD_1LC1RE_1LG1LA_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1811_04 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LE1LD_1LC0LC_0RA1RB_1RG1RE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1RE1RD_1RC0RC_0LA1LB_1LG1LE_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1811_05 : ~halts (TM_from_str "1RB0LE_1LC1RF_1LE1RD_---0RC_1LA0LA_0LF0RG_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1RE1LD_---0LC_1RA0RA_0RF0LG_1LB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1811_06 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RD0LC_0LA0RB_1LC0LA_0RA1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1LD0RC_0RA0LB_1RC0RA_0LA1LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1811_07 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RD0LC_1LA0RB_1LC0LA_1RA1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1LD0RC_1RA0LB_1RC0RA_1LA1LG_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1811_08 : ~halts (TM_from_str "1RB0LE_1RC---_1LD0RA_1RF1LA_1RD0LA_1RC0RG_0LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD0LA_1LF1RA_1LD0RA_1LC0LG_0RD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1811_09 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD0RB_1RE0RG_1LF0RD_1LB0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD0LB_1LE0LG_1RF0LD_1RB0RF_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1811_10 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD0RF_1LE0LC_1LA0LD_1RG---_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD0LF_1RE0RC_1RA0RD_1LG---_0LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1811_11 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0LC_1LA0RE_0RF0LA_0LD0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0RC_1RA0LE_0LF0RA_0RD0LG_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1811_12 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RB_1LB0RA_1LA0LF_1LE0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LB_1RB0LA_1RA0RF_1RE0LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1811_13 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RD_1LA0LG_0LA0LF_1RF1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LD_1RA0RG_0RA0RF_1LF1RE_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1811_14 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD1RE_0LA1LD_0RA1LF_---0LG_1RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD1LE_0RA1RD_0LA1RF_---0RG_1LE1RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1811_15 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD1RF_1RB0LA_1RC0LC_0RG---_0LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD1LF_1LB0RA_1LC0RC_0LG---_0RB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1811_16 : ~halts (TM_from_str "1RB0LE_1RC0RF_0LD1RG_---1LA_0LF1LD_1RC0LF_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_0RD1LG_---1RA_0RF1RD_1LC0RF_1LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1811_17 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0LF_1LA1RG_1LA0LA_1LG1RB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0RF_1RA1LG_1RA0RA_1RG1LB_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1811_18 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD1RA_1LA1RG_1LA0LA_1RB0RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD1LA_1RA1LG_1RA0RA_1LB0LC_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1811_19 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1LB_1LA---_1LF1LE_1LA1RF_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD1RB_1RA---_1RF1RE_1RA1LF_0LA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1811_20 : ~halts (TM_from_str "1RB0LE_1RC0RG_1RD1RC_1LA0RE_0RF0LA_0LD0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1LD1LC_1RA0LE_0LF0RA_0RD0RE_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1811_21 : ~halts (TM_from_str "1RB0LE_1RC1LD_1LD---_1RG0RE_1RD0LF_1LE0LE_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RD_1RD---_1LG0LE_1LD0RF_1RE0RE_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1811_22 : ~halts (TM_from_str "1RB0LE_1RC1LG_1RD0RG_0RE1RD_1LF1RF_0LA0RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RG_1LD0LG_0LE1LD_1RF1LF_0RA0LB_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1811_23 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1RG_1LE0LD_0RF0LC_1RF0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1LG_1RE0RD_0LF0RC_1LF0LA_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1811_24 : ~halts (TM_from_str "1RB0LE_1RC1RB_1LD0LA_1RE1RE_0LG0LF_---0RD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LB_1RD0RA_1LE1LE_0RG0RF_---0LD_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
