(* CTL7D_2364.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2364) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2364_00 : ~halts (TM_from_str "1RB1LD_1LC0RB_0LE0LD_1RC0LA_0LG1RF_1RE0RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LB_0RE0RD_1LC0RA_0RG1LF_1LE0LD_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2364_01 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RE1LA_1RE0LC_0LF0RA_---1LG_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1LE1RA_1LE0RC_0RF0LA_---1RG_1LC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2364_02 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LA1RA_0LA1LB_0RG0RF_0RF1RC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1RA1LA_0RA1RB_0LG0LF_0LF1LC_---1LB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2364_03 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LF0LD_1RE0LE_0RB1LG_0RA0RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1RF0RD_1LE0RE_0LB1RG_0LA0LD_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2364_04 : ~halts (TM_from_str "1RB1LD_1LC1RE_1RF0LD_1RE0LE_0RB1LG_0RA1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1LF0RD_1LE0RE_0LB1RG_0LA1RF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2364_05 : ~halts (TM_from_str "1RB1LD_1RC---_1LD0LD_1RE0LC_0RF0RG_1LC0RA_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RD0RD_1LE0RC_0LF0LG_1RC0LA_1RE1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2364_06 : ~halts (TM_from_str "1RB1LD_1RC0LA_0LD1RE_1LB1LA_0RA1RF_0RG1LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_0RD1LE_1RB1RA_0LA1LF_0LG1RB_---0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2364_07 : ~halts (TM_from_str "1RB1LD_1RC0LA_1LA1RE_1LF1RC_0RG1LB_0RG0LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_1RA1LE_1RF1LC_0LG1RB_0LG0RE_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2364_08 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LD0RC_0RB0LA_1RA1LF_1LG0LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1RD0LC_0LB0RA_1LA1RF_1RG0RB_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2364_09 : ~halts (TM_from_str "1RB1LD_1RC0LE_1LD0RC_0RB0LA_1RF1LG_1RB---_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1RD0LC_0LB0RA_1LF1RG_1LB---_0RF0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2364_10 : ~halts (TM_from_str "1RB1LD_1RC0LF_1RD0RA_0RE---_1LF0RF_1LB0LG_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1LD0LA_0LE---_1RF0LF_1RB0RG_1RF0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2364_11 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA0RD_0RG1RE_0LF0LE_1RF0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA0LD_0LG1LE_0RF0RE_1LF0LA_---0RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2364_12 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RB_0LA0LE_0LF0LC_0RA1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LB_0RA0RE_0RF0RC_0LA1RG_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2364_13 : ~halts (TM_from_str "1RB1LD_1RC0RA_1LA1RB_0LA0LE_0LF0LC_1LB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_1RA1LB_0RA0RE_0RF0RC_1RB1RG_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2364_14 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0RA_0LA1LE_0LF0LG_0RB---_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0LA_0RA1RE_0RF0RG_0LB---_1LA1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2364_15 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RG_1LA0LD_1RF1RB_0LA1RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA1LG_1RA0RD_1LF1LB_0RA1LE_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2364_16 : ~halts (TM_from_str "1RB1LD_1RC1LA_1LA0RF_0LA1LE_1LB0LA_1RG0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RA_1RA0LF_0RA1RE_1RB0RA_1LG0LE_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2364_17 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LA0LE_1LB0LF_---1LG_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RA0RE_1RB0RF_---1RG_0RE1RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2364_18 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LE0LA_1RG0LF_1LB0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RE0RA_1LG0RF_1RB0RG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2364_19 : ~halts (TM_from_str "1RB1LD_1RC1LB_1RD0RB_1LE1RF_1LA0LE_0RG1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1LD0LB_1RE1LF_1RA0RE_0LG1RA_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2364_20 : ~halts (TM_from_str "1RB1LD_1RC1LB_1RD0RF_0RE0LB_1LF0RG_0LA1RF_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1LD0LF_0LE0RB_1RF0LG_0RA1LF_0RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2364_21 : ~halts (TM_from_str "1RB1LD_1RC1LE_1RD---_1RE0LF_1LA0RA_0LG0LD_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RE_1LD---_1LE0RF_1RA0LA_0RG0RD_1LC1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2364_22 : ~halts (TM_from_str "1RB1LD_1RC1RB_1RD0RG_1RE0LD_1LF1LC_0RA1LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1LD0LG_1LE0RD_1RF1RC_0LA1RA_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2364_23 : ~halts (TM_from_str "1RB1LE_0LC0RE_1RD1LC_---0LA_1RF1LG_1LA1RF_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LE_1LD1RC_---0RA_1LF1RG_1RA1LF_1LB1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2364_24 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LA0LD_1LE1LD_1LA1LB_---1RG_1RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LF_1RA0RD_1RE1RD_1RA1RB_---1LG_1LD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
