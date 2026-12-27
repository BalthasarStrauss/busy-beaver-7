(* CTL7D_2921.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2921) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2921_00 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0LD_0LC0LG_0RF1RA_1LA1RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RA0RD_0RC0RG_0LF1LA_1RA1LF_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2921_01 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0LD_0LC1LG_0RF1RA_1LA1RF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RA0RD_0RC1RG_0LF1LA_1RA1LF_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2921_02 : ~halts (TM_from_str "1RB0LA_1LC0RF_1LG1LD_0LE1LA_1RA0LC_0RD0RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_1RG1RD_0RE1RA_1LA0RC_0LD0LE_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2921_03 : ~halts (TM_from_str "1RB0LA_1LC0RG_0LE1LD_0LC0LB_1RF0LG_0RA---_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LG_0RE1RD_0RC0RB_1LF0RG_0LA---_1LE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2921_04 : ~halts (TM_from_str "1RB0LA_1LC1LF_1RD1LB_1RA0RE_---0RF_0RG0RC_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RF_1LD1RB_1LA0LE_---0LF_0LG0LC_1RG1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2921_05 : ~halts (TM_from_str "1RB0LA_1LC1RA_0LG0LD_0LE0RE_1RF1LB_0RA1RF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LA_0RG0RD_0RE0LE_1LF1RB_0LA1LF_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2921_06 : ~halts (TM_from_str "1RB0LA_1LC1RB_0RE1RD_1LF0RC_1RD---_1LA1LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LB_0LE1LD_1RF0LC_1LD---_1RA1RG_0RF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2921_07 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RD_0RG0LE_1RF1LE_0RA1LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LD_0LG0RE_1LF1RE_0LA1RD_---0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2921_08 : ~halts (TM_from_str "1RB0LA_1RC1RD_0RD0RG_1LE0RA_0LF0LE_1RG1LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LD_0LD0LG_1RE0LA_0RF0RE_1LG1RA_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2921_09 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD1RG_1LF1LE_---1LD_0LG0LF_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD1LG_1RF1RE_---1RD_0RG0RF_1LF0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2921_10 : ~halts (TM_from_str "1RB0LB_0RC0LF_1LD0RE_1RE0RG_0LA1LE_1LG0RF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RF_1RD0LE_1LE0LG_0RA1RE_1RG0LF_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2921_11 : ~halts (TM_from_str "1RB0LB_0RC0RG_0LD0RA_1LE0RB_0LA1LF_0LC---_1LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LG_0RD0LA_1RE0LB_0RA1RF_0RC---_1RG1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2921_12 : ~halts (TM_from_str "1RB0LB_0RC1LC_1LD0RG_0LE1LF_1LG1RF_1LG---_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1RD0LG_0RE1RF_1RG1LF_1RG---_0RA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2921_13 : ~halts (TM_from_str "1RB0LB_0RC1LD_1RD0RD_1LE0LG_1LA0LF_1LG---_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RD_1LD0LD_1RE0RG_1RA0RF_1RG---_0RA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2921_14 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1RB_1RE1RC_0LA1LF_0LD1LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD1LB_1LE1LC_0RA1RF_0RD1RE_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2921_15 : ~halts (TM_from_str "1RB0LB_1LA1LC_1LE0LD_0RE1LF_1RF---_0RA1RG_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA1RC_1RE0RD_0LE1RF_1LF---_0LA1LG_0LF0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2921_16 : ~halts (TM_from_str "1RB0LB_1LC0LF_0RB0LD_1LE0LA_1RB1RC_0RE1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RF_0LB0RD_1RE0RA_1LB1LC_0LE1LG_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2921_17 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LD0LB_1LA0LF_1RB1RF_0LB1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1RD0RB_1RA0RF_1LB1LF_0RB1LG_1LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2921_18 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RE0LD_1LA0RC_0RA0RF_0LF1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1LE0RD_1RA0LC_0LA0LF_0RF1LG_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2921_19 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RF0RD_0LF0LE_1LB---_1RE1RC_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LG_1LF0LD_0RF0RE_1RB---_1LE1LC_1RA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2921_20 : ~halts (TM_from_str "1RB0LB_1LC1LG_1LD0LC_0RE0RB_---1RF_1RA0RE_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RG_1RD0RC_0LE0LB_---1LF_1LA0LE_1RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2921_21 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LF0LD_1RE0LG_0RB1LC_---0LA_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1RF0RD_1LE0RG_0LB1RC_---0RA_1LC1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2921_22 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE1LD_0RA0LC_1RB0RF_0RD---_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_1LE1RD_0LA0RC_1LB0LF_0LD---_0LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2921_23 : ~halts (TM_from_str "1RB0LB_1RC0LC_1LD1RF_1LA0LE_1RF0LF_0RC1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RC_1RD1LF_1RA0RE_1LF0RF_0LC1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2921_24 : ~halts (TM_from_str "1RB0LB_1RC0RD_1LD0RG_1RA1RE_---0LF_1LB1LF_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LD_1RD0LG_1LA1LE_---0RF_1RB1RF_0RA1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
