(* CTL7D_3814.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3814) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3814_00 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD1LC_0LE0LA_1RF---_1RF0LG_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD1RC_0RE0RA_1LF---_1LF0RG_0LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3814_01 : ~halts (TM_from_str "1RB0LC_1LA0RF_1LD0LG_0RE0RD_1LB0LD_1RA0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1RD0RG_0LE0LD_1RB0RD_1LA0LA_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3814_02 : ~halts (TM_from_str "1RB0LC_1LA1LE_0RD0RF_1LB0RA_1LG1RC_1LD1RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RE_0LD0LF_1RB0LA_1RG1LC_1RD1LC_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3814_03 : ~halts (TM_from_str "1RB0LC_1LA1RD_0RA1LG_1LE1RC_0LA0RF_1RC1LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_0LA1RG_1RE1LC_0RA0LF_1LC1RD_---0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3814_04 : ~halts (TM_from_str "1RB0LC_1LA1RE_1RD0LA_0LD1RA_1RF0RG_0LE0RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1LD0RA_0RD1LA_1LF0LG_0RE0LB_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3814_05 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LF0LD_1RA1LA_1RD0LE_---0LG_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_0RF0RD_1LA1RA_1LD0RE_---0RG_1LB0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3814_06 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RB1LD_1RE1LA_1RC1LE_0RG0LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1LB1RD_1LE1RA_1LC1RE_0LG0RE_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3814_07 : ~halts (TM_from_str "1RB0LC_1LC1LB_1RD1LA_0RG1RE_---0RF_0LC0RB_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RB_1LD1RA_0LG1LE_---0LF_0RC0LB_1RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3814_08 : ~halts (TM_from_str "1RB0LC_1LC1LG_1RF0LD_1LE1LB_1RE0RD_0RA0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RG_1LF0RD_1RE1RB_1LE0LD_0LA0RA_---0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3814_09 : ~halts (TM_from_str "1RB0LC_1LC1RD_1RF1LA_0RE1RE_1RF0LG_1RB0RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1LF1RA_0LE1LE_1LF0RG_1LB0LF_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3814_10 : ~halts (TM_from_str "1RB0LC_1LC1RF_0LG1LD_1RE0LA_1LA0RF_1LA1RE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_0RG1RD_1LE0RA_1RA0LF_1RA1LE_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3814_11 : ~halts (TM_from_str "1RB0LC_1RC---_0RD1RC_1LE0RG_1LF1RD_1RE0LA_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_0LD1LC_1RE0LG_1RF1LD_1LE0RA_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3814_12 : ~halts (TM_from_str "1RB0LC_1RC0LG_1LD0RA_---0RE_1LB1LF_0LE1LE_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RG_1RD0LA_---0LE_1RB1RF_0RE1RE_1RA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3814_13 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA0LD_0LC0LC_1RF1RG_0RC0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RA0RD_0RC0RC_1LF1LG_0LC0LE_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3814_14 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RB_0LE1LA_0RF0LG_0LA1LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0LB_0RE1RA_0LF0RG_0RA1RF_1RF---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3814_15 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1RA_1LE0LD_0LF1LG_1RA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD1LA_1RE0RD_0RF1RG_1LA0RF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3814_16 : ~halts (TM_from_str "1RB0LC_1RC0RF_1RD1RG_1LE0LD_0RA0LF_0LE1LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1LD1LG_1RE0RD_0LA0RF_0RE1RE_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3814_17 : ~halts (TM_from_str "1RB0LC_1RC1LF_1LD1LG_0LE1LD_1RF---_1RA0RF_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RF_1RD1RG_0RE1RD_1LF---_1LA0LF_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3814_18 : ~halts (TM_from_str "1RB0LC_1RC1LG_1RD1LA_0RE0LG_1RF1RC_0LC---_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RG_1LD1RA_0LE0RG_1LF1LC_0RC---_1RC1RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3814_19 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0LD_1RC0LF_0RD0RG_1RG1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RA0RD_1LC0RF_0LD0LG_1LG1RD_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3814_20 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD1LD_1LA0LE_1LG1RF_0RB1LD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD1RD_1RA0RE_1RG1LF_0LB1RD_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3814_21 : ~halts (TM_from_str "1RB0LC_1RC1RF_0LD1RG_1LA0LE_1LB1LD_0RA0RD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_0RD1LG_1RA0RE_1RB1RD_0LA0LD_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3814_22 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD0RE_1RF0LE_0RF0LD_1LD1RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LG_1RD0LE_1LF0RE_0LF0RD_1RD1LA_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3814_23 : ~halts (TM_from_str "1RB0LD_0LC---_0LD1LC_1RE0LE_0RF1LA_1LG0RC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC---_0RD1RC_1LE0RE_0LF1RA_1RG0LC_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3814_24 : ~halts (TM_from_str "1RB0LD_0LC0RF_1RE0RD_0LE0LF_1LA0RC_0RC0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LF_1LE0LD_0RE0RF_1RA0LC_0LC0RG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
