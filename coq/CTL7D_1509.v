(* CTL7D_1509.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1509) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1509_00 : ~halts (TM_from_str "1RB0LE_0LC0LF_1RD1LB_1RE1LF_0RE0RA_0LD1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0RF_1LD1RB_1LE1RF_0LE0LA_0RD1RG_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1509_01 : ~halts (TM_from_str "1RB0LE_0LC0RA_---1LD_0RE1LC_1RA1RF_0LG1LF_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LA_---1RD_0LE1RC_1LA1LF_0RG1RF_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1509_02 : ~halts (TM_from_str "1RB0LE_0LC0RC_0RD1LC_1LE1LA_1LF0LG_1LA1LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LC_0LD1RC_1RE1RA_1RF0RG_1RA1RC_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1509_03 : ~halts (TM_from_str "1RB0LE_0LC0RF_0RA0RD_1RE0LF_1LA0LG_1RC---_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LF_0LA0LD_1LE0RF_1RA0RG_1LC---_1RA0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1509_04 : ~halts (TM_from_str "1RB0LE_0LC1LB_1RF0RD_1LE1RA_1LA0RE_1RG0RC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RB_1LF0LD_1RE1LA_1RA0LE_1LG0LC_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1509_05 : ~halts (TM_from_str "1RB0LE_0RC---_0RD0LA_1LE1RA_1LF0LC_0LG1LF_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_0LD0RA_1RE1LA_1RF0RC_0RG1RF_1LB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1509_06 : ~halts (TM_from_str "1RB0LE_0RC---_0RD1RE_1LB0LA_1RF1LD_1LC1LG_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_0LD1LE_1RB0RA_1LF1RD_1RC1RG_0RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1509_07 : ~halts (TM_from_str "1RB0LE_0RC---_1RD1RC_1LE1RG_1RF0LA_1LF0LC_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1LD1LC_1RE1LG_1LF0RA_1RF0RC_0RF1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1509_08 : ~halts (TM_from_str "1RB0LE_0RC0LB_1RD---_1LE0RB_0LF1LD_0LA0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RB_1LD---_1RE0LB_0RF1RD_0RA0LG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1509_09 : ~halts (TM_from_str "1RB0LE_0RC0LE_1RD0LA_1LB0RD_1LF0LC_0LG0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RE_1LD0RA_1RB0LD_1RF0RC_0RG0RC_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1509_10 : ~halts (TM_from_str "1RB0LE_0RC0LF_1LD1RC_0LA1RF_1LA0LB_---0RG_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RF_1RD1LC_0RA1LF_1RA0RB_---0LG_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1509_11 : ~halts (TM_from_str "1RB0LE_0RC0RA_0LD0RA_1RC1LA_1LF0RF_0LC0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_0RD0LA_1LC1RA_1RF0LF_0RC0RG_1RE---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1509_12 : ~halts (TM_from_str "1RB0LE_0RC0RA_0LD0RF_1LE0RD_1LA0LD_0RG---_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_0RD0LF_1RE0LD_1RA0RD_0LG---_0LB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1509_13 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0RF_1LE1LC_1LA0LF_1RB1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD0LF_1RE1RC_1RA0RF_1LB1RG_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1509_14 : ~halts (TM_from_str "1RB0LE_0RC0RA_1LD0RG_0LE1LC_1LA1LF_0RD---_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LA_1RD0LG_0RE1RC_1RA1RF_0LD---_1LC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1509_15 : ~halts (TM_from_str "1RB0LE_0RC0RB_1LD0RA_1LE---_1LG1LF_0RB1LD_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LB_1RD0LA_1RE---_1RG1RF_0LB1RD_0RA1RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1509_16 : ~halts (TM_from_str "1RB0LE_0RC0RC_0RD0LA_1LE0LA_1LF0LG_1LA1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LC_0LD0RA_1RE0RA_1RF0RG_1RA1RF_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1509_17 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0RA_1RC0LC_1LF1LG_0LA1LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0LA_1LC0RC_1RF1RG_0RA1RC_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1509_18 : ~halts (TM_from_str "1RB0LE_0RC0RD_1LA0RF_1LC1RB_1RB0LC_0RG0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LD_1RA0LF_1RC1LB_1LB0RC_0LG0RE_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1509_19 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0RD_1LE---_1LA1LE_0LF1RG_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD0LD_1RE---_1RA1RE_0RF1LG_0LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1509_20 : ~halts (TM_from_str "1RB0LE_0RC0RG_0RD1RB_1LE0LD_1LF---_0LA1LG_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_0LD1LB_1RE0RD_1RF---_0RA1RG_0LA0LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1509_21 : ~halts (TM_from_str "1RB0LE_0RC0RG_1RD1RF_0RE0RG_1LF0LA_0LA0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LG_1LD1LF_0LE0LG_1RF0RA_0RA0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1509_22 : ~halts (TM_from_str "1RB0LE_0RC1LE_0LD0RA_1LB1LG_1LF0LA_1RB1LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RE_0RD0LA_1RB1RG_1RF0RA_1LB1RC_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1509_23 : ~halts (TM_from_str "1RB0LE_0RC1LE_1RD0RG_1LE0RF_1RB0LF_1RA0LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RE_1LD0LG_1RE0LF_1LB0RF_1LA0RE_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1509_24 : ~halts (TM_from_str "1RB0LE_0RC1LF_1RD---_1RE0RD_0LB0LA_1LE1LG_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RF_1LD---_1LE0LD_0RB0RA_1RE1RG_1LB1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
