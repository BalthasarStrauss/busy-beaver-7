(* CTL7D_5689.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5689) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5689_00 : ~halts (TM_from_str "1RB1LG_1LC---_1LD0RC_1RE0RC_1LF1RD_1LD0LA_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_1RD0LC_1LE0LC_1RF1LD_1RD0RA_1RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5689_01 : ~halts (TM_from_str "1RB1LG_1LC0LE_1LA1LD_1LB1RE_0LB0RF_0RA1RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_1RA1RD_1RB1LE_0RB0LF_0LA1LC_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5689_02 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1RB_1LE1LA_0LC1LF_1RF0RC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_1RD1LB_1RE1RA_0RC1RF_1LF0LC_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5689_03 : ~halts (TM_from_str "1RB1LG_1LC1LF_1LD1RC_1RF0LE_1LB0LE_---1RA_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RF_1RD1LC_1LF0RE_1RB0RE_---1LA_0LC0LG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5689_04 : ~halts (TM_from_str "1RB1LG_1RC0RB_1LD0LF_1LA1LE_---0LA_0RC1RB_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1RD0RF_1RA1RE_---0RA_0LC1LB_0LB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5689_05 : ~halts (TM_from_str "1RB1LG_1RC0RG_0RD1RB_0LE1RE_1RF---_0LA0RF_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LG_0LD1LB_0RE1LE_1LF---_0RA0LF_1RF0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5689_06 : ~halts (TM_from_str "1RB1RA_0LC0RA_---1LD_1RA0LE_1LG0LF_0RD0LE_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LA_---1RD_1LA0RE_1RG0RF_0LD0RE_0LB1RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5689_07 : ~halts (TM_from_str "1RB1RA_0RC1LB_0LD0RA_1LE0LF_1LG0LF_1LA0LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RB_0RD0LA_1RE0RF_1RG0RF_1RA0RD_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5689_08 : ~halts (TM_from_str "1RB1RA_1LC0LD_---1LD_1LE1LG_1RF1LG_0RF0RA_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_---1RD_1RE1RG_1LF1RG_0LF0LA_0RF0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5689_09 : ~halts (TM_from_str "1RB1RA_1LC0LF_0LE0LD_0RB0LC_0RA0LG_1RA0RF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_0RE0RD_0LB0RC_0LA0RG_1LA0LF_---0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5689_10 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RE0LD_0LC0LA_1RF0RG_0RA0RA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LE0RD_0RC0RA_1LF0LG_0LA0LA_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5689_11 : ~halts (TM_from_str "1RB1RA_1LC1LF_1RA0LD_0LE1LF_1LF---_0RG0LG_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_1LA0RD_0RE1RF_1RF---_0LG0RG_1RD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5689_12 : ~halts (TM_from_str "1RB1RA_1RC0LD_1LD1RF_1LE1RD_---1LF_1LG0RC_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RD_1RD1LF_1RE1LD_---1RF_1RG0LC_0LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5689_13 : ~halts (TM_from_str "1RB1RA_1RC0LF_1LD1RE_0RA1LC_1LA0LB_0RA1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RF_1RD1LE_0LA1RC_1RA0RB_0LA1RG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5689_14 : ~halts (TM_from_str "1RB1RA_1RC0RB_1LD1LE_1LC0LA_1LC0RF_---0RG_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1RD1RE_1RC0RA_1RC0LF_---0LG_0LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5689_15 : ~halts (TM_from_str "1RB1RB_1RC---_0RD1RA_0LE0LD_1LF1LG_0RG1LD_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC---_0LD1LA_0RE0RD_1RF1RG_0LG1RD_1LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5689_16 : ~halts (TM_from_str "1RB1RC_0LA1LD_1LB1RD_1LE0RC_0RF0LD_---1RG_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1RD_1RB1LD_1RE0LC_0LF0RD_---1LG_1RD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5689_17 : ~halts (TM_from_str "1RB1RC_0LC0RA_0RF1RD_1LE0RE_0RG0LF_1LD0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LA_0LF1LD_1RE0LE_0LG0RF_1RD0RA_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5689_18 : ~halts (TM_from_str "1RB1RC_0LC0RA_1LD1LB_1LE0LF_0RE1LA_0LG---_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC0LA_1RD1RB_1RE0RF_0LE1RA_0RG---_0LE1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5689_19 : ~halts (TM_from_str "1RB1RC_1LA1LF_---1RD_1RE0LG_0RB0RF_1RA1LF_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1RF_---1LD_1LE0RG_0LB0LF_1LA1RF_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5689_20 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RA1LD_1LE0LF_0RA---_0LG1LF_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1LA1RD_1RE0RF_0LA---_0RG1RF_0LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5689_21 : ~halts (TM_from_str "1RB1RC_1LC0RC_1RA0RD_1LG1LE_0LF1RC_0RA1LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LC_1LA0LD_1RG1RE_0RF1LC_0LA1RF_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5689_22 : ~halts (TM_from_str "1RB1RC_1LC0RE_1RA0LD_0RA1LD_1LF0RF_1LG0LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1LA0RD_0LA1RD_1RF0LF_1RG0RD_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5689_23 : ~halts (TM_from_str "1RB1RC_1RC1RD_1LD1RF_0RG1LE_1LB0LF_1RA0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LD_1RD1LF_0LG1RE_1RB0RF_1LA0RD_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5689_24 : ~halts (TM_from_str "1RB1RC_1RC1RG_1LD0RC_1LF0LE_0RF1LE_0LD1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LG_1RD0LC_1RF0RE_0LF1RE_0RD1LA_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
