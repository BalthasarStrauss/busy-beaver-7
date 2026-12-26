(* CTL7D_2326.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2326) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2326_00 : ~halts (TM_from_str "1RB0RD_0RC0LE_0RD0LA_1LE0LA_1LF0LG_1LB0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RE_0LD0RA_1RE0RA_1RF0RG_1RB0RA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2326_01 : ~halts (TM_from_str "1RB0RD_0RC0RB_1LD0RA_1LE1LG_0LA1LF_0LD0LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LB_1RD0LA_1RE1RG_0RA1RF_0RD0RA_0LF---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2326_02 : ~halts (TM_from_str "1RB0RD_0RC1LE_0LD0RG_1RE0LG_1LB0RF_---1LC_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RE_0RD0LG_1LE0RG_1RB0LF_---1RC_0RA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2326_03 : ~halts (TM_from_str "1RB0RD_0RC1RA_1LD1RG_1LE0LD_0LF0RF_1LA1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LA_1RD1LG_1RE0RD_0RF0LF_1RA1RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2326_04 : ~halts (TM_from_str "1RB0RD_0RC1RC_1LD---_1LE0RG_1LG0LF_1LA0LA_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LC_1RD---_1RE0LG_1RG0RF_1RA0RA_0RE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2326_05 : ~halts (TM_from_str "1RB0RD_1LB1LC_1LD0LC_0RE0LF_0RB1RE_1LG0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RB1RC_1RD0RC_0LE0RF_0LB1LE_1RG0RA_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2326_06 : ~halts (TM_from_str "1RB0RD_1LC---_0LD1LC_1RE0LG_1RF0LD_1RA0RE_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RD1RC_1LE0RG_1LF0RD_1LA0LE_0RD1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2326_07 : ~halts (TM_from_str "1RB0RD_1LC---_0LE1LD_1LC1RG_1RF0LC_0RE0RA_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RE1RD_1RC1LG_1LF0RC_0LE0LA_1RD1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2326_08 : ~halts (TM_from_str "1RB0RD_1LC---_0LF1RA_0RE0RG_1LB1LG_1LD1LF_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RF1LA_0LE0LG_1RB1RG_1RD1RF_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2326_09 : ~halts (TM_from_str "1RB0RD_1LC0LD_1RA1LB_1RF0RE_1RA1LC_0RG---_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RD_1LA1RB_1LF0LE_1LA1RC_0LG---_0RC0RG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2326_10 : ~halts (TM_from_str "1RB0RD_1LC0LD_1RE0LD_1LB1LC_0RG0RF_1RA0RC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RD_1LE0RD_1RB1RC_0LG0LF_1LA0LC_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2326_11 : ~halts (TM_from_str "1RB0RD_1LC0LF_1RA0LB_1RE0LB_0RB0RC_0LB1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RF_1LA0RB_1LE0RB_0LB0LC_0RB1RG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2326_12 : ~halts (TM_from_str "1RB0RD_1LC0LG_0RF0LD_1LE1LB_0LC0LE_1RF0RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RG_0LF0RD_1RE1RB_0RC0RE_1LF0LA_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2326_13 : ~halts (TM_from_str "1RB0RD_1LC0RA_0LF0RD_0RF1RE_1LF1RG_1LA0LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_0RF0LD_0LF1LE_1RF1LG_1RA0RB_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2326_14 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_1RF0LD_0RG1LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RD_1LA0RC_1LF0RD_0LG1RA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2326_15 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_1RF0LD_1RG1LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RD_1LA0RC_1LF0RD_1LG1RA_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2326_16 : ~halts (TM_from_str "1RB0RD_1LC0RF_---1LD_0LE1LG_0RA0RG_0RE1RA_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_---1RD_0RE1RG_0LA0LG_0LE1LA_0RD0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2326_17 : ~halts (TM_from_str "1RB0RD_1LC1LC_1RF1LD_1RE0LB_0LB1LB_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RC_1LF1RD_1LE0RB_0RB1RB_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2326_18 : ~halts (TM_from_str "1RB0RD_1LC1RA_1RG1LD_0RE0RC_1LA0LF_1LE0LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_1LG1RD_0LE0LC_1RA0RF_1RE0RC_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2326_19 : ~halts (TM_from_str "1RB0RD_1LC1RD_0LA0RA_1LE1RA_0LF1LG_1LC1LE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LD_0RA0LA_1RE1LA_0RF1RG_1RC1RE_---1RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2326_20 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_0RF1RG_1RD1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RD_1LA0RC_0LF1LG_1LD1LA_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2326_21 : ~halts (TM_from_str "1RB0RD_1LC1RG_1LE0LD_1LC0RE_1RA0LF_1LD1RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_1RE0RD_1RC0LE_1LA0RF_1RD1LC_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2326_22 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LD0LF_1RG1RE_---1LC_1LC1LD_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LF_1RD0RF_1LG1LE_---1RC_1RC1RD_0RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2326_23 : ~halts (TM_from_str "1RB0RD_1RC1LE_0LD1RG_0RA0LB_0LD1LF_0RF1LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RE_0RD1LG_0LA0RB_0RD1RF_0LF1RB_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2326_24 : ~halts (TM_from_str "1RB0RD_1RC1LF_1LD1LC_1RB0LE_0RG1LB_1LE1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RF_1RD1RC_1LB0RE_0LG1RB_1RE1LA_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
