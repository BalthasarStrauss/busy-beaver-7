(* CTL7D_4046.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4046) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4046_00 : ~halts (TM_from_str "1RB0RG_1LC1RC_---1LD_0RE0LE_1RF1LF_1RA1LB_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_---1RD_0LE0RE_1LF1RF_1LA1RB_1LE0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4046_01 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RA1RD_1RE0RD_1LF0LE_1RB1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_1LA1LD_1LE0LD_1RF0RE_1LB1RE_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4046_02 : ~halts (TM_from_str "1RB0RG_1LC1RD_0RD0LB_1RE0RC_1RA1LF_0LE1LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_0LD0RB_1LE0LC_1LA1RF_0RE1RE_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4046_03 : ~halts (TM_from_str "1RB0RG_1LC1RD_1RB1LB_---0LE_0LF0LE_1RF0RG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_1LB1RB_---0RE_0RF0RE_1LF0LG_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4046_04 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LA0LD_0LB0RD_1RA1RF_0RA---_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1RA0RD_0RB0LD_1LA1LF_0LA---_0LC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4046_05 : ~halts (TM_from_str "1RB0RG_1LC1RE_1RB0LD_1RC0LC_1LB0RF_1RA1RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1LB0RD_1LC0RC_1RB0LF_1LA1LB_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4046_06 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD0LC_1RE0LD_1RE0RF_1RA1LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD0RC_1LE0RD_1LE0LF_1LA1RA_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4046_07 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD1LB_1LE0LC_1RF---_0RA0RB_0RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD1RB_1RE0RC_1LF---_0LA0LB_0LD1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4046_08 : ~halts (TM_from_str "1RB0RG_1RC0LC_1LD0RF_1RA0LE_1LD0LD_0RB0RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RC_1RD0LF_1LA0RE_1RD0RD_0LB0LD_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4046_09 : ~halts (TM_from_str "1RB0RG_1RC0LE_1RD0RB_1RE0RA_1LF0LE_1LC0LB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1LD0LB_1LE0LA_1RF0RE_1RC0RB_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4046_10 : ~halts (TM_from_str "1RB0RG_1RC0LF_0RD1RD_1LE0LA_1LB1RA_0LA0LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_0LD1LD_1RE0RA_1RB1LA_0RA0RB_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4046_11 : ~halts (TM_from_str "1RB0RG_1RC0RE_1RD1RA_1LE---_1LG0LF_1RF1LE_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_1LD1LA_1RE---_1RG0RF_1LF1RE_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4046_12 : ~halts (TM_from_str "1RB0RG_1RC0RF_0RD1LF_1LE0LE_0LF0LB_1RA0LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_0LD1RF_1RE0RE_0RF0RB_1LA0RD_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4046_13 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD1RF_1LE0LD_0LF1LE_1RA0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD1LF_1RE0RD_0RF1RE_1LA0RF_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4046_14 : ~halts (TM_from_str "1RB0RG_1RC1LB_0LB1RD_1RA0RE_1LE0RF_---0RA_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RB_0RB1LD_1LA0LE_1RE0LF_---0LA_1RG0RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4046_15 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD1LC_0RE0LD_1RA1LF_0LG---_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD1RC_0LE0RD_1LA1RF_0RG---_1LE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4046_16 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD1LE_1RA0LC_1LF1LD_0RD---_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD1RE_1LA0RC_1RF1RD_0LD---_0LB1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4046_17 : ~halts (TM_from_str "1RB0RG_1RC1RE_1LD1RB_0LF0LE_0LA0LC_0RA0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LE_1RD1LB_0RF0RE_0RA0RC_0LA0RF_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4046_18 : ~halts (TM_from_str "1RB1LA_0LC1LC_1RE1LD_1RE0LF_1LA0RC_1LA0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RC_1LE1RD_1LE0RF_1RA0LC_1RA0RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4046_19 : ~halts (TM_from_str "1RB1LA_0LC1LD_---0RD_1LA0LE_1RF0LF_0RG0LC_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RD_---0LD_1RA0RE_1LF0RF_0LG0RC_1RD1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4046_20 : ~halts (TM_from_str "1RB1LA_0LC1LD_1RA1LA_1LC1RE_0RD1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RD_1LA1RA_1RC1LE_0LD1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4046_21 : ~halts (TM_from_str "1RB1LA_0LC1LD_1RC1LA_1LC1RE_0RD1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RD_1LC1RA_1RC1LE_0LD1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4046_22 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD0LA_0LE1RF_0LA1LE_1RG1RC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1LD0RA_0RE1LF_0RA1RE_1LG1LC_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4046_23 : ~halts (TM_from_str "1RB1LA_0RC0LF_0RD0RB_1LD1LE_0LA1LA_1LG1LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_0LD0LB_1RD1RE_0RA1RA_1RG1RC_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4046_24 : ~halts (TM_from_str "1RB1LA_0RC0LF_1RD0LA_1RE1RG_1LF1LF_0LA1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_1LD0RA_1LE1LG_1RF1RF_0RA1RE_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
