(* CTL7D_2528.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2528) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2528_00 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD1RA_1RE0LE_0RB0LF_0LC1LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD1LA_1LE0RE_0LB0RF_0RC1RE_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2528_01 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD1RF_0LE1LD_0RB0LG_1RC0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD1LF_0RE1RD_0LB0RG_1LC0LA_---0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2528_02 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LB0LF_1RA1LD_1RG1LC_---1LG_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1RB0RF_1LA1RD_1LG1RC_---1RG_0LA0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2528_03 : ~halts (TM_from_str "1RB0LE_1RC1RD_1RD1RC_1LA0RF_1LC0LA_1RB0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1LD1LC_1RA0LF_1RC0RA_1LB0LG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2528_04 : ~halts (TM_from_str "1RB0LE_1RC1RD_1RD1RC_1LA0RF_1LC0LA_1RB0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1LD1LC_1RA0LF_1RC0RA_1LB0LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2528_05 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD---_0RG1LE_1LA0LE_0RE0RD_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD---_0LG1RE_1RA0RE_0LE0LD_0LB0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2528_06 : ~halts (TM_from_str "1RB0LE_1RC1RF_1LD1RE_0RA0LA_1RD0LC_1LA1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1RD1LE_0LA0RA_1LD0RC_1RA1LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2528_07 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD0RG_1LA1RF_1RB0LF_1RA1LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD0LG_1RA1LF_1LB0RF_1LA1RE_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2528_08 : ~halts (TM_from_str "1RB0LE_1RC1RF_1RD1RC_1LA1LG_1LA0LE_0RA1RC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_1LD1LC_1RA1RG_1RA0RE_0LA1LC_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2528_09 : ~halts (TM_from_str "1RB0LF_0LC0RC_0RD1LA_1RE1LA_0LA1LE_1LD0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LC_0LD1RA_1LE1RA_0RA1RE_1RD0RG_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2528_10 : ~halts (TM_from_str "1RB0LF_0LC1RC_---0RD_0RE1RA_1LF1RF_1RE1LG_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LC_---0LD_0LE1LA_1RF1LF_1LE1RG_1RA1RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2528_11 : ~halts (TM_from_str "1RB0LF_0RC---_1LD0RF_1LE0LA_1RA0LD_0LA0RG_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1RD0LF_1RE0RA_1LA0RD_0RA0LG_0RE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2528_12 : ~halts (TM_from_str "1RB0LF_0RC0RA_0RD0RA_1LE0LD_1LA0LG_1LA0LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0LD0LA_1RE0RD_1RA0RG_1RA0RD_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2528_13 : ~halts (TM_from_str "1RB0LF_0RC0RA_0RD0RC_1RE---_1RF0LA_1LA0LG_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_0LD0LC_1LE---_1LF0RA_1RA0RG_0RE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2528_14 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RE_1LE0RE_0LF0LG_1RA0LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LE_1RE0LE_0RF0RG_1LA0RA_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2528_15 : ~halts (TM_from_str "1RB0LF_0RC0RE_1RD0LD_1LE1RG_1RA0LF_0LD1LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_1LD0RD_1RE1LG_1LA0RF_0RD1RA_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2528_16 : ~halts (TM_from_str "1RB0LF_0RC0RG_0RD1RG_1RE---_0LA0RA_1LA1LF_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0LD1LG_1LE---_0RA0LA_1RA1RF_1LE0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2528_17 : ~halts (TM_from_str "1RB0LF_0RC0RG_1LD1RD_0LE0RF_1RC0LC_1LA1RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1RD1LD_0RE0LF_1LC0RC_1RA1LD_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2528_18 : ~halts (TM_from_str "1RB0LF_0RC1LB_1LD0RF_1LE0RC_0LF0LD_1RG0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RB_1RD0LF_1RE0LC_0RF0RD_1LG0RA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2528_19 : ~halts (TM_from_str "1RB0LF_0RC1RA_1RD1RB_1RE0RG_1RF0RC_1LA0LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1LD1LB_1LE0LG_1LF0LC_1RA0RF_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2528_20 : ~halts (TM_from_str "1RB0LF_0RC1RC_1RD1LA_1LE0RB_0LB1LE_1RA0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LC_1LD1RA_1RE0LB_0RB1RE_1LA0RG_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2528_21 : ~halts (TM_from_str "1RB0LF_1LC---_0LD1LC_1RE0LA_0RF0RC_1RG0LD_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_0RD1RC_1LE0RA_0LF0LC_1LG0RD_1LB1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2528_22 : ~halts (TM_from_str "1RB0LF_1LC0LA_1RB1LD_1RE1RA_1LE0RD_---1LG_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RA_1LB1RD_1LE1LA_1RE0LD_---1RG_0RC0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2528_23 : ~halts (TM_from_str "1RB0LF_1LC0LG_1RD0RD_1RE1LD_0RB1LA_1RE0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RG_1LD0LD_1LE1RD_0LB1RA_1LE0RE_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2528_24 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LG1LD_1LE0LF_1LF1RE_1LA1LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RG1RD_1RE0RF_1RF1LE_1RA1RC_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
