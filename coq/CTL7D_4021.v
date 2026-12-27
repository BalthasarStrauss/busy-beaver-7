(* CTL7D_4021.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4021) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4021_00 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LA1LD_1LC0LC_1LA0RF_0RG1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RA1RD_1RC0RC_1RA0LF_0LG1LB_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4021_01 : ~halts (TM_from_str "1RB1RF_1LC1RE_1LD0LD_1LE0LC_1RA0RB_0RD1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_1RD0RD_1RE0RC_1LA0LB_0LD1LG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4021_02 : ~halts (TM_from_str "1RB1RF_1LC1RG_1RD0LC_1LE1LA_0LB0LE_---0RB_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_1LD0RC_1RE1RA_0RB0RE_---0LB_1LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4021_03 : ~halts (TM_from_str "1RB1RF_1RC---_1RD1RG_1LE0LF_1LC0LD_0LD0RB_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1LD1LG_1RE0RF_1RC0RD_0RD0LB_1LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4021_04 : ~halts (TM_from_str "1RB1RF_1RC---_1RD1RG_1LE0LF_1RC0LD_0LD0RB_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1LD1LG_1RE0RF_1LC0RD_0RD0LB_1LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4021_05 : ~halts (TM_from_str "1RB1RF_1RC0LB_1LD1RE_1RA1LB_0RG0RD_---0LE_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_1RD1LE_1LA1RB_0LG0LD_---0RE_0LB1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4021_06 : ~halts (TM_from_str "1RB1RF_1RC0LC_0RD1LG_0LE0RF_1LF---_1RA0LF_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RC_0LD1RG_0RE0LF_1RF---_1LA0RF_0RD0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4021_07 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LD---_0LB1LE_1RF0RB_0RG1RA_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RD_1RD---_0RB1RE_1LF0LB_0LG1LA_1LA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4021_08 : ~halts (TM_from_str "1RB1RF_1RC1RA_1RD0RA_1LE0LF_---1LC_1LG1LD_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LA_1LD0LA_1RE0RF_---1RC_1RG1RD_1RB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4021_09 : ~halts (TM_from_str "1RB1RF_1RC1RD_1LD0LE_1RA0LC_1LC1LC_0RD1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LD_1RD0RE_1LA0RC_1RC1RC_0LD1LG_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4021_10 : ~halts (TM_from_str "1RB1RG_0LB0RC_1RD0RA_1LE0LD_1RA1LF_1RD0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB0LC_1LD0LA_1RE0RD_1LA1RF_1LD0RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4021_11 : ~halts (TM_from_str "1RB1RG_0LC0RA_---0RD_1LE1LB_0LF1LE_1RG0LG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LA_---0LD_1RE1RB_0RF1RE_1LG0RG_1LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4021_12 : ~halts (TM_from_str "1RB1RG_0LC1LG_0LD1LB_1RE0LE_1RF---_1RF1RA_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RG_0RD1RB_1LE0RE_1LF---_1LF1LA_1RB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4021_13 : ~halts (TM_from_str "1RB1RG_0RC0LB_1LD0RA_1LE0LC_1RF1LD_1RD1LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RB_1RD0LA_1RE0RC_1LF1RD_1LD1RC_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4021_14 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LC1RD_---1LE_1RB0LF_1LE0LE_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1RC1LD_---1RE_1LB0RF_1RE0RE_0RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4021_15 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD0RE_0LE0LF_1LA1RC_0LD---_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LB_1RD0LE_0RE0RF_1RA1LC_0RD---_0LC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4021_16 : ~halts (TM_from_str "1RB1RG_0RC0RD_1LA1RC_0RE0LF_1LF---_0LF0LA_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LD_1RA1LC_0LE0RF_1RF---_0RF0RA_1RF0LG") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4021_17 : ~halts (TM_from_str "1RB1RG_0RC0RE_1LC1LD_1RB0LF_1RA0LE_0LE0LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LE_1RC1RD_1LB0RF_1LA0RE_0RE0RA_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4021_18 : ~halts (TM_from_str "1RB1RG_0RC1LC_1RD1RE_1LB0LD_0RA1RF_0RB0LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RC_1LD1LE_1RB0RD_0LA1LF_0LB0RF_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4021_19 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD0LC_1LE0RC_0RF0LC_1RD1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LB_1RD0RC_1RE0LC_0LF0RC_1LD1LA_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4021_20 : ~halts (TM_from_str "1RB1RG_0RC1RC_1LD0RA_1LE1LD_0LF0LD_0RG---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LC_1RD0LA_1RE1RD_0RF0RD_0LG---_1LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4021_21 : ~halts (TM_from_str "1RB1RG_0RC1RD_1RD0LF_1RE0RC_1LF0RA_1LC0LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LD_1LD0RF_1LE0LC_1RF0LA_1RC0RC_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4021_22 : ~halts (TM_from_str "1RB1RG_1LC---_1RD1RC_1LE1LG_0RA0LF_0LD0LF_0RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LD1LC_1RE1RG_0LA0RF_0RD0RF_0LE1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4021_23 : ~halts (TM_from_str "1RB1RG_1LC0LB_0RF0RD_---0RE_1LF1RA_1LA1RG_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_0LF0LD_---0LE_1RF1LA_1RA1LG_0LE1LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4021_24 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RD0LB_1RE0RC_0RA1RB_1LB1RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_1LD0RB_1LE0LC_0LA1LB_1RB1LE_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
