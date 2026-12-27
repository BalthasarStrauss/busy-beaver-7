(* CTL7D_4226.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4226) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4226_00 : ~halts (TM_from_str "1RB1RB_1LC0RF_0LD1LB_0LE0RB_1RF0LC_0RA0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LF_0RD1RB_0RE0LB_1LF0RC_0LA0LG_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4226_01 : ~halts (TM_from_str "1RB1RB_1RC0RF_1LD1LE_1LA1RC_0LC1LC_0RG1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LF_1RD1RE_1RA1LC_0RC1RC_0LG1LA_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4226_02 : ~halts (TM_from_str "1RB1RC_0LA---_1RD0RC_0LE0RE_1RG0LF_1LE1LF_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA---_1LD0LC_0RE0LE_1LG0RF_1RE1RF_0LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4226_03 : ~halts (TM_from_str "1RB1RC_0LA0RF_1RD0LC_1LE0RA_1LG1LA_0LE1RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LF_1LD0RC_1RE0LA_1RG1RA_0RE1LB_---1RE") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4226_04 : ~halts (TM_from_str "1RB1RC_0LC1RF_1LD1LC_1LE0LC_1RE0RB_0RG0RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1LF_1RD1RC_1RE0RC_1LE0LB_0LG0LA_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4226_05 : ~halts (TM_from_str "1RB1RC_0RC---_0RD1LF_1LE1RD_1LB0LA_1LC0LG_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_0LD1RF_1RE1LD_1RB0RA_1RC0RG_1RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4226_06 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RE_1LD0LA_1LF1RA_1LG0LF_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD1LE_1RD0RA_1RF1LA_1RG0RF_1LE1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4226_07 : ~halts (TM_from_str "1RB1RC_0RC0RF_1RD1RA_0RE0LD_1RF---_1LB0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LF_1LD1LA_0LE0RD_1LF---_1RB0RG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4226_08 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD0RD_0LE0LD_0RF0LF_1RA1LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LG_1RD0LD_0RE0RD_0LF0RF_1LA1RF_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4226_09 : ~halts (TM_from_str "1RB1RC_0RC1LF_1LD1RA_1LE0LE_0RA0LA_---0LG_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC1RF_1RD1LA_1RE0RE_0LA0RA_---0RG_1RB0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4226_10 : ~halts (TM_from_str "1RB1RC_1LA0LE_1LE0RD_1LE1RF_0RB1LF_1RG1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_1RE0LD_1RE1LF_0LB1RF_1LG1RE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4226_11 : ~halts (TM_from_str "1RB1RC_1LA0LE_1RC0RD_1LA1RF_0RB1LF_1RG1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_1LC0LD_1RA1LF_0LB1RF_1LG1RE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4226_12 : ~halts (TM_from_str "1RB1RC_1LA0RG_1RF0LD_1LE1LD_1RE0RA_1RA1LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LG_1LF0RD_1RE1RD_1LE0LA_1LA1RB_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4226_13 : ~halts (TM_from_str "1RB1RC_1LA1RG_---1LD_1RE0LD_1LF0RF_1LA1LF_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_---1RD_1LE0RD_1RF0LF_1RA1RF_1LA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4226_14 : ~halts (TM_from_str "1RB1RC_1LB0RA_1LD0LE_0LA1LC_1LF1LA_---1LG_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RB0LA_1RD0RE_0RA1RC_1RF1RA_---1RG_0RC0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4226_15 : ~halts (TM_from_str "1RB1RC_1LC0LG_0RF0LD_1LE0LA_0LB0RB_0RA1RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RG_0LF0RD_1RE0RA_0RB0LB_0LA1LC_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4226_16 : ~halts (TM_from_str "1RB1RC_1LC0RD_1LD0RD_0LE1LD_1RF0LF_0RB1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LD_1RD0LD_0RE1RD_1LF0RF_0LB1RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4226_17 : ~halts (TM_from_str "1RB1RC_1LC0RE_1LD0LB_1RA1LC_1RA0RF_---1RG_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LE_1RD0RB_1LA1RC_1LA0LF_---1LG_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4226_18 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LD0LB_0RE1LG_1RB1LE_1LB0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RD0RB_0LE1RG_1LB1RE_1RB0LE_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4226_19 : ~halts (TM_from_str "1RB1RC_1LC1LF_1LD0RA_1LE1LC_1RF0LG_---0LE_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RF_1RD0LA_1RE1RC_1LF0RG_---0RE_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4226_20 : ~halts (TM_from_str "1RB1RC_1LC1RG_1LD0RA_0RB1LE_1LF0LC_0LA0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LG_1RD0LA_0LB1RE_1RF0RC_0RA0RG_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4226_21 : ~halts (TM_from_str "1RB1RC_1RC0LE_1RD0RF_1LE0RG_1LB0LB_1RC---_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RE_1LD0LF_1RE0LG_1RB0RB_1LC---_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4226_22 : ~halts (TM_from_str "1RB1RC_1RC1LD_1LB1RF_0LC1LE_0RA1LG_1RA0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RD_1RB1LF_0RC1RE_0LA1RG_1LA0LB_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4226_23 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0LB_1LE0LE_1RF0LC_1RG1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_1RD0RB_1RE0RE_1LF0RC_1LG1LA_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4226_24 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RF_1RA0LE_1RB0LD_1RA1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_1RD0LF_1LA0RE_1LB0RD_1LA1LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
