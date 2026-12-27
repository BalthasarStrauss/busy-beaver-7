(* CTL7D_4156.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4156) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4156_00 : ~halts (TM_from_str "1RB0LA_0RC1LF_1RD0LA_1LE0RG_---1LF_0LB0LF_1RC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1RF_1LD0RA_1RE0LG_---1RF_0RB0RF_1LC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4156_01 : ~halts (TM_from_str "1RB0LA_0RC1RD_1LD0RA_1LE0RF_1LA0LD_1LD1RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LD_1RD0LA_1RE0LF_1RA0RD_1RD1LG_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4156_02 : ~halts (TM_from_str "1RB0LA_1LB1LC_1LA0LD_1LE0RE_1RF---_1RC0RG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB1RC_1RA0RD_1RE0LE_1LF---_1LC0LG_0LB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4156_03 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RC1LA_1RF0LE_1LD0LG_0RB0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1LC1RA_1LF0RE_1RD0RG_0LB0LD_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4156_04 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LA0LD_0LC0RD_0RF1RG_1LA1RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RA0RD_0RC0LD_0LF1LG_1RA1LF_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4156_05 : ~halts (TM_from_str "1RB0LA_1LC1LB_1RD0LD_1RE1RG_0RF---_1LF1RA_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RB_1LD0RD_1LE1LG_0LF---_1RF1LA_1LC1RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4156_06 : ~halts (TM_from_str "1RB0LA_1LC1RA_0LD0LC_0LE0RC_1RE1RF_0RG1LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LA_0RD0RC_0RE0LC_1LE1LF_0LG1RD_1LA---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4156_07 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LA0LD_1LC1LF_0RB1RE_0LG1LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_1RA0RD_1RC1RF_0LB1LE_0RG1RC_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4156_08 : ~halts (TM_from_str "1RB0LA_1LC1RE_1LG1RD_1LA1LD_1RF0RB_1LG1LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_1RG1LD_1RA1RD_1LF0LB_1RG1RB_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4156_09 : ~halts (TM_from_str "1RB0LA_1RC0LE_0RD0RF_1LA0LB_0RA0LC_1LD1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RE_0LD0LF_1RA0RB_0LA0RC_1RD1LG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4156_10 : ~halts (TM_from_str "1RB0LA_1RC0LE_1LD1RF_0RF0LB_0LD1LB_0RA1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RE_1RD1LF_0LF0RB_0RD1RB_0LA1LG_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4156_11 : ~halts (TM_from_str "1RB0LA_1RC0RA_0RD0RG_0LE1RA_1RD1LF_1RC0LF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_0LD0LG_0RE1LA_1LD1RF_1LC0RF_1RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4156_12 : ~halts (TM_from_str "1RB0LA_1RC0RA_0RD1RE_0LE0RF_1RF---_1LG0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_0LD1LE_0RE0LF_1LF---_1RG0RG_1LB0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4156_13 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RB_1LE0LD_0LF0LC_1LG0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LB_1RE0RD_0RF0RC_1RG0RA_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4156_14 : ~halts (TM_from_str "1RB0LA_1RC0RG_1RD0LE_1LE1RF_0LE1LA_0RF0RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1LD0RE_1RE1LF_0RE1RA_0LF0LD_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4156_15 : ~halts (TM_from_str "1RB0LA_1RC1LD_1LB0RE_0RA0LB_0RF0RA_1LA1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RD_1RB0LE_0LA0RB_0LF0LA_1RA1LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4156_16 : ~halts (TM_from_str "1RB0LA_1RC1RF_1LD1RE_1RB0LC_0RF---_0RB0LG_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LF_1RD1LE_1LB0RC_0LF---_0LB0RG_1RA1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4156_17 : ~halts (TM_from_str "1RB0LA_1RC1RG_1RD1LE_1LE0RC_1RF1LA_1RA0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1LD1RE_1RE0LC_1LF1RA_1LA0RD_---0LF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4156_18 : ~halts (TM_from_str "1RB0LB_0LB1RC_0RD---_1LE0RE_0LF0LF_1RG0LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RB1LC_0LD---_1RE0LE_0RF0RF_1LG0RG_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4156_19 : ~halts (TM_from_str "1RB0LB_0LC1LE_1RB1LD_1LC1LA_---1LF_0RG1RD_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RE_1LB1RD_1RC1RA_---1RF_0LG1LD_0LC1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4156_20 : ~halts (TM_from_str "1RB0LB_0LC1RF_0RE1LD_0LE0LA_1RA1LG_1LB0RF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LF_0LE1RD_0RE0RA_1LA1RG_1RB0LF_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4156_21 : ~halts (TM_from_str "1RB0LB_0RC0RG_1RD1RA_1LE0LD_0LF1LC_0RF1RC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LG_1LD1LA_1RE0RD_0RF1RC_0LF1LC_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4156_22 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD0RB_1LE---_1LF0LF_1RF1LC_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD0LB_1RE---_1RF0RF_1LF1RC_0RA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4156_23 : ~halts (TM_from_str "1RB0LB_0RC1RA_1RD0RG_1LE0RD_0RB0LF_0LE0LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LA_1LD0LG_1RE0LD_0LB0RF_0RE0RA_0RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4156_24 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LF1LD_1LA0LF_1RF0RC_1RG1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_0RF1RD_1RA0RF_1LF0LC_1LG1RC_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
