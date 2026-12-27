(* CTL7D_4000.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4000) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4000_00 : ~halts (TM_from_str "1RB0RD_0RC0RF_1LD1LE_0LE0RG_1RF0LC_0RA1LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LF_1RD1RE_0RE0LG_1LF0RC_0LA1RE_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4000_01 : ~halts (TM_from_str "1RB0RD_0RC0RF_1LD1LG_0LE0RG_1RF0LC_0RA---_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LF_1RD1RG_0RE0LG_1LF0RC_0LA---_1LC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4000_02 : ~halts (TM_from_str "1RB0RD_0RC1LA_1LA1LD_1RA0LE_1LD0LF_1LG1LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RA_1RA1RD_1LA0RE_1RD0RF_1RG1RE_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4000_03 : ~halts (TM_from_str "1RB0RD_1LB1LC_1LD0LC_0RE0LF_0RB1RE_1LG0LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RB1RC_1RD0RC_0LE0RF_0LB1LE_1RG0RA_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4000_04 : ~halts (TM_from_str "1RB0RD_1LC---_1LG0RD_0LE1LD_1RF0LF_0RC1LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1RG0LD_0RE1RD_1LF0RF_0LC1RA_1RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4000_05 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RA1LA_1LC1RE_0RF0RA_1RG1LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RB_1LA1RA_1RC1LE_0LF0LA_1LG1RD_1LC---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4000_06 : ~halts (TM_from_str "1RB0RD_1LC0LE_1LD0LD_1RA0LC_1RG1RF_0RE---_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RE_1RD0RD_1LA0RC_1LG1LF_0LE---_1LB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4000_07 : ~halts (TM_from_str "1RB0RD_1LC0RD_0LF1LA_1LB1RE_0LF0RA_1LA1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LD_0RF1RA_1RB1LE_0RF0LA_1RA1RG_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4000_08 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_0RF1LD_0RG1RC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RD_1LA0RC_0LF1RD_0LG1LC_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4000_09 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_1RF1RG_1RB1LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RD_1LA0RC_1LF1LG_1LB1RA_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4000_10 : ~halts (TM_from_str "1RB0RD_1LC0RF_---1RA_1RE0LE_1RF0LB_1LG0LA_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_---1LA_1LE0RE_1LF0RB_1RG0RA_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4000_11 : ~halts (TM_from_str "1RB0RD_1LC1LC_---0LD_1RE0LE_1RF1LC_1LG0LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RC_---0RD_1LE0RE_1LF1RC_1RG0RA_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4000_12 : ~halts (TM_from_str "1RB0RD_1LC1LE_0RD0LB_1RA0LE_1LD0LF_0LG1RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_0LD0RB_1LA0RE_1RD0RF_0RG1LD_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4000_13 : ~halts (TM_from_str "1RB0RD_1LC1LE_0RD0LB_1RG1RA_1LB1RF_---0RB_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_0LD0RB_1LG1LA_1RB1LF_---0LB_1LE0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4000_14 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LD_1LA0LC_0RF0RA_1RB0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RD_1RA0RC_0LF0LA_1LB0LG_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4000_15 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_0RF0RD_1RG1RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RD_1LA0RC_0LF0LD_1LG1LC_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4000_16 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_0RF1RB_1RG0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RD_1LA0RC_0LF1LB_1LG0LA_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4000_17 : ~halts (TM_from_str "1RB0RD_1RC---_1LD0LG_1RG0LE_1LC1RF_1RA0RF_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC---_1RD0RG_1LG0RE_1RC1LF_1LA0LF_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4000_18 : ~halts (TM_from_str "1RB0RD_1RC0LE_1RD0RF_1LE---_0LF0LB_1LB1RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RE_1LD0LF_1RE---_0RF0RB_1RB1LG_1LF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4000_19 : ~halts (TM_from_str "1RB0RD_1RC0RA_0LA---_1LE0LF_1LD1RD_1LG0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LA_0RA---_1RE0RF_1RD1LD_1RG0RG_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4000_20 : ~halts (TM_from_str "1RB0RD_1RC0RC_1LD0LG_1RA0LE_0LD0LF_1RF1LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LC_1RD0RG_1LA0RE_0RD0RF_1LF1RE_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4000_21 : ~halts (TM_from_str "1RB0RD_1RC0RE_1RD0RC_1LB0LF_---1LF_0LG1RC_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LE_1LD0LC_1RB0RF_---1RF_0RG1LC_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4000_22 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LD1RA_1RA0LE_1LD0LD_1RG---_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LF_1RD1LA_1LA0RE_1RD0RD_1LG---_1RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4000_23 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD0RE_1RA0LE_0LD0LF_1LE1LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD0LE_1LA0RE_0RD0RF_1RE1RE_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4000_24 : ~halts (TM_from_str "1RB0RD_1RC1RA_1LD0RB_0RG1RE_1LE1LF_1LB0LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LA_1RD0LB_0LG1LE_1RE1RF_1RB0RE_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
