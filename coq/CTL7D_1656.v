(* CTL7D_1656.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1656) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1656_00 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0RF_0RG1LE_0RB1RE_0RA1LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0LF_0LG1RE_0LB1LE_0LA1RB_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1656_01 : ~halts (TM_from_str "1RB1LC_0LA1RE_1LD0LA_1RE1LC_0RG1RF_0RB1LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LE_1RD0RA_1LE1RC_0LG1LF_0LB1RB_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1656_02 : ~halts (TM_from_str "1RB1LC_0LA1RE_1RD0LG_1LE1RC_1LB0LF_0LA1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LE_1LD0RG_1RE1LC_1RB0RF_0RA1RF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1656_03 : ~halts (TM_from_str "1RB1LC_0LC0RA_1RB1LD_0LE0LG_1LA0LF_1LE0RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LA_1LB1RD_0RE0RG_1RA0RF_1RE0LF_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1656_04 : ~halts (TM_from_str "1RB1LC_0LC0RD_0LA1LA_1RE1RC_0RB1RF_0RG0LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_0RA1RA_1LE1LC_0LB1LF_0LG0RB_---0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1656_05 : ~halts (TM_from_str "1RB1LC_0LC1LE_1LA0LD_1LC1LG_---0RF_0RD1RF_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RE_1RA0RD_1RC1RG_---0LF_0LD1LF_1RE0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1656_06 : ~halts (TM_from_str "1RB1LC_0LC1RE_---1LD_1RE0LG_0RF0LF_1RG1RA_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1LE_---1RD_1LE0RG_0LF0RF_1LG1LA_1RA0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1656_07 : ~halts (TM_from_str "1RB1LC_0RC---_1RD1RE_1LE1RC_0RD1LF_1LA1LG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_1LD1LE_1RE1LC_0LD1RF_1RA1RG_0RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1656_08 : ~halts (TM_from_str "1RB1LC_0RC0LE_1RD1LF_1LE0RD_1LB0LD_1RG0RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0RE_1LD1RF_1RE0LD_1RB0RD_1LG0LA_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1656_09 : ~halts (TM_from_str "1RB1LC_1LA---_1LD0RD_0RE1LG_1RB1RF_1LA1RD_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA---_1RD0LD_0LE1RG_1LB1LF_1RA1LD_0RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1656_10 : ~halts (TM_from_str "1RB1LC_1LA0LA_1RD1LG_---0RE_0RD0RF_1LF1LB_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RA_1LD1RG_---0LE_0LD0LF_1RF1RB_1RB1LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1656_11 : ~halts (TM_from_str "1RB1LC_1LA0LE_1LD1RB_1LB0LD_1LD1RF_0RG---_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RE_1RD1LB_1RB0RD_1RD1LF_0LG---_1LE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1656_12 : ~halts (TM_from_str "1RB1LC_1LA0LE_1RD0LA_1RE1RB_---1RF_0RG1RB_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RE_1LD0RA_1LE1LB_---1LF_0LG1LB_1RC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1656_13 : ~halts (TM_from_str "1RB1LC_1LA0LE_1RD1RE_1RA0RC_1RB0LF_---1LG_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RE_1LD1LE_1LA0LC_1LB0RF_---1RG_0RA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1656_14 : ~halts (TM_from_str "1RB1LC_1LA0LF_1RD0LF_1RG0RE_1RD0RB_1LC0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RF_1LD0RF_1LG0LE_1LD0LB_1RC0RC_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1656_15 : ~halts (TM_from_str "1RB1LC_1LA0RC_0RD1LE_1LD1RA_1RB0LF_1LA0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LC_0LD1RE_1RD1LA_1LB0RF_1RA0RG_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1656_16 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0RG_1LA0RA_0LD1RF_---1RC_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0LG_1RA0LA_0RD1LF_---1LC_0LD0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1656_17 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD0LA_0RE0LD_1RF---_1RB0LD_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD0RA_0LE0RD_1LF---_1LB0RD_1LD1RF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1656_18 : ~halts (TM_from_str "1RB1LC_1LA1LC_1RD0LE_0RB0RC_0LA1LF_1LG0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RC_1LD0RE_0LB0LC_0RA1RF_1RG0LA_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1656_19 : ~halts (TM_from_str "1RB1LC_1LA1LC_1RD0LE_0RB0RC_0LA1LF_1LG0RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RC_1LD0RE_0LB0LC_0RA1RF_1RG0LB_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1656_20 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA0LC_0RF1RE_1RC0RE_1RA1RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA0RC_0LF1LE_1LC0LE_1LA1LG_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1656_21 : ~halts (TM_from_str "1RB1LC_1LA1RG_1LD---_0LE0LA_1LF0LG_1RB0RE_0RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LG_1RD---_0RE0RA_1RF0RG_1LB0LE_0LF0LF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1656_22 : ~halts (TM_from_str "1RB1LC_1LC0RE_0LF0LD_0RA1LA_1LD1RE_---0LG_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_0RF0RD_0LA1RA_1RD1LE_---0RG_1LE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1656_23 : ~halts (TM_from_str "1RB1LC_1LC0RF_1RE0LD_0LE0LC_1RA0RA_0RG0RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LF_1LE0RD_0RE0RC_1LA0LA_0LG0LD_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1656_24 : ~halts (TM_from_str "1RB1LC_1LC1LD_1LF1LA_1RE1RD_1RC0RF_1RG0LC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RD_1RF1RA_1LE1LD_1LC0LF_1LG0RC_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
