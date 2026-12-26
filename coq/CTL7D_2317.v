(* CTL7D_2317.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2317) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2317_00 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD0RG_1LA0LA_0LE0RF_1RB1RB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD0LG_1RA0RA_0RE0LF_1LB1LB_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2317_01 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RG_1LA0LA_0LF0RC_---0RA_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LG_1RA0RA_0RF0LC_---0LA_1RB1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2317_02 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD1RG_1LA0LA_1LE1RF_1LE0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD1LG_1RA0RA_1RE1LF_1RE0RG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2317_03 : ~halts (TM_from_str "1RB0LD_0RC1RE_1RD1LD_1LA0RF_0RA0LF_1RG0RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1LD1RD_1RA0LF_0LA0RF_1LG0LD_---0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2317_04 : ~halts (TM_from_str "1RB0LD_0RC1RE_1RD1RB_1LA1LD_0RF1RF_0RG1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1LD1LB_1RA1RD_0LF1LF_0LG1LB_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2317_05 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LD0RA_1LE1LD_0LA1LC_1RG1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_1RD0LA_1RE1RD_0RA1RC_1LG1LA_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2317_06 : ~halts (TM_from_str "1RB0LD_0RC1RF_1RD1LF_1RE0LA_1LD1RA_0RD0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_1LD1RF_1LE0RA_1RD1LA_0LD0LG_0LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2317_07 : ~halts (TM_from_str "1RB0LD_1LC---_0LG0LD_1RE0LE_0RF1LA_1LC1RE_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_0RG0RD_1LE0RE_0LF1RA_1RC1LE_1LB0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2317_08 : ~halts (TM_from_str "1RB0LD_1LC---_0RD1RA_1LE1RC_1LF1LG_0LA1LE_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_0LD1LA_1RE1LC_1RF1RG_0RA1RE_0RE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2317_09 : ~halts (TM_from_str "1RB0LD_1LC0RD_1RF0RA_0LE0RG_1LF1RG_1LA0LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LD_1LF0LA_0RE0LG_1RF1LG_1RA0RB_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2317_10 : ~halts (TM_from_str "1RB0LD_1LC0RE_---1LD_1LA0LA_1RB1RF_0RG1RB_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_---1RD_1RA0RA_1LB1LF_0LG1LB_0LC1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2317_11 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LD1LB_1RE1LG_0RA0LF_0RG1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1RD1RB_1LE1RG_0LA0RF_0LG1RA_0RB---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2317_12 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LD1LC_1LA0LG_1RG0RF_---1RB_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1RD1RC_1RA0RG_1LG0LF_---1LB_1RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2317_13 : ~halts (TM_from_str "1RB0LD_1LC0RF_---1LD_1LE0LB_1LA1LE_1RG1LA_1RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_---1RD_1RE0RB_1RA1RE_1LG1RA_1LD1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2317_14 : ~halts (TM_from_str "1RB0LD_1LC0RG_1LA1RC_1LC0LE_1LF0LE_1LD---_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LG_1RA1LC_1RC0RE_1RF0RE_1RD---_0LB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2317_15 : ~halts (TM_from_str "1RB0LD_1LC1LB_1RE1RD_1LB1LA_---1RF_0RA0RG_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RB_1LE1LD_1RB1RA_---1LF_0LA0LG_1LC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2317_16 : ~halts (TM_from_str "1RB0LD_1RC---_0RD1RC_0LE1LE_1RF1RG_1LD0RA_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_0LD1LC_0RE1RE_1LF1LG_1RD0LA_1LA0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2317_17 : ~halts (TM_from_str "1RB0LD_1RC---_1LA1RG_1LF0LE_0RB1LC_0RG1RA_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RA1LG_1RF0RE_0LB1RC_0LG1LA_0RE1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2317_18 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LD0RE_1RA0LA_0RF1RG_1LG0RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_1RD0LE_1LA0RA_0LF1LG_1RG0LC_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2317_19 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LD1RC_0LG1LE_1RF1LA_1RA0RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_1RD1LC_0RG1RE_1LF1RA_1LA0LC_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2317_20 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0LF_---1LE_0RC0LG_0LE0RG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0RF_---1RE_0LC0RG_0RE0LG_1LE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2317_21 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD1RE_1LA0LA_0RF0RA_1RG1RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD1LE_1RA0RA_0LF0LA_1LG1LB_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2317_22 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD0RF_1LE0LD_1LB0LA_1RA1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD0LF_1RE0RD_1RB0RA_1LA1LG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2317_23 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RB_1LE0LA_0LF0LG_1LA0LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_0LD0LB_1RE0RA_0RF0RG_1RA0RF_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2317_24 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD0RF_1LA0LA_1RB0RG_0RD---_0LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RD0LF_1RA0RA_1LB0LG_0LD---_0RG1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
