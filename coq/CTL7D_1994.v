(* CTL7D_1994.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1994) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1994_00 : ~halts (TM_from_str "1RB0LF_0LC0RC_1RD1LA_1LE1LG_1LA1LE_1LE0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LC_1LD1RA_1RE1RG_1RA1RE_1RE0RG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1994_01 : ~halts (TM_from_str "1RB0LF_0LC0RD_---1LA_0RE1LD_1LF1LA_1LG0LC_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_---1RA_0LE1RD_1RF1RA_1RG0RC_1RA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1994_02 : ~halts (TM_from_str "1RB0LF_0LC0RD_0RG1LA_1LE0RF_1LF---_1RA1RC_1RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LD_0LG1RA_1RE0LF_1RF---_1LA1LC_1LD1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1994_03 : ~halts (TM_from_str "1RB0LF_0LC1RA_1RE1LD_1LC0LA_1RG0RB_0RG1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LA_1LE1RD_1RC0RA_1LG0LB_0LG1RF_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1994_04 : ~halts (TM_from_str "1RB0LF_0LC1RE_0LD1LC_0RA1LG_0RF1RE_0LD0LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LE_0RD1RC_0LA1RG_0LF1LE_0RD0RA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1994_05 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1RE_1RE1RA_1LA0RD_0LG1LD_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_0LD1LE_1LE1LA_1RA0LD_0RG1RD_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1994_06 : ~halts (TM_from_str "1RB0LF_0RC---_1RD1RG_1LE1LD_0RA0RD_0LE0LD_0RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1LD1LG_1RE1RD_0LA0LD_0RE0RD_0LF1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1994_07 : ~halts (TM_from_str "1RB0LF_0RC0LB_0LD1RC_1RE0RC_1LF---_1LD1LG_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_0RD1LC_1LE0LC_1RF---_1RD1RG_1LD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1994_08 : ~halts (TM_from_str "1RB0LF_0RC0LE_1LD1RB_1LE0LB_0LA0RD_0RC1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RE_1RD1LB_1RE0RB_0RA0LD_0LC1RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1994_09 : ~halts (TM_from_str "1RB0LF_0RC0LF_1RD0LA_1RE0RG_1LC1RB_1LA0LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RF_1LD0RA_1LE0LG_1RC1LB_1RA0RD_0RE---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1994_10 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD1LE_1RE0LG_0RB1LC_1LG---_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD1RE_1LE0RG_0LB1RC_1RG---_0RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1994_11 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD0LD_1LE---_1LA0LE_1RB1RE_1LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1LD0RD_1RE---_1RA0RE_1LB1LE_1RF1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1994_12 : ~halts (TM_from_str "1RB0LF_0RC1LA_0LD0RD_1LE1RE_0RG1LA_1RE0LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RA_0RD0LD_1RE1LE_0LG1RA_1LE0RB_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1994_13 : ~halts (TM_from_str "1RB0LF_0RC1LA_1RD0LE_1LE0RB_1RB0LD_1LG0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RA_1LD0RE_1RE0LB_1LB0RD_1RG0LE_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1994_14 : ~halts (TM_from_str "1RB0LF_0RC1RC_1RD0RG_1RE0RA_0LF0RC_1LD0LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LC_1LD0LG_1LE0LA_0RF0LC_1RD0RC_1RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1994_15 : ~halts (TM_from_str "1RB0LF_0RC1RE_1LB0LD_0RE0RC_1RF1LE_1RC1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1RB0RD_0LE0LC_1LF1RE_1LC1RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1994_16 : ~halts (TM_from_str "1RB0LF_0RC1RE_1RD1LE_1LB0RG_1RA0LC_1RB1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LE_1LD1RE_1RB0LG_1LA0RC_1LB1RC_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1994_17 : ~halts (TM_from_str "1RB0LF_0RC1RF_1LC0LD_0RE0LE_1RA0LG_---1RE_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LF_1RC0RD_0LE0RE_1LA0RG_---1LE_1RB0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1994_18 : ~halts (TM_from_str "1RB0LF_1LC---_1LE0RD_1RC0LE_1LD1LF_1LG1RG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1RE0LD_1LC0RE_1RD1RF_1RG1LG_1LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1994_19 : ~halts (TM_from_str "1RB0LF_1LC---_1RE1LD_1LB1LC_0RG1LA_1RE0LE_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_1LE1RD_1RB1RC_0LG1RA_1LE0RE_0RA1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1994_20 : ~halts (TM_from_str "1RB0LF_1LC0RA_---1RD_1RB1RE_0RF0RB_1LG1LF_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_---1LD_1LB1LE_0LF0LB_1RG1RF_1RA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1994_21 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LA1RD_1RE1RE_1RC0RG_1LA0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RA1LD_1LE1LE_1LC0LG_1RA0RA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1994_22 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LC1RD_1RA1RE_1LF0RG_1LA0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RC1LD_1LA1LE_1RF0LG_1RA0RA_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1994_23 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LD0RC_0LE0RF_1LF---_1LA0RG_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RD0LC_0RE0LF_1RF---_1RA0LG_1RB0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1994_24 : ~halts (TM_from_str "1RB0LF_1LC0RA_1LE1LD_0RD0LC_0RF0LB_0LF1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1RE1RD_0LD0RC_0LF0RB_0RF1LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
