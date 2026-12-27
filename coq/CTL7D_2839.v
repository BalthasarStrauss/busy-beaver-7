(* CTL7D_2839.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2839) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2839_00 : ~halts (TM_from_str "1RB1RF_1RC1RA_1LD0LD_0LG0LE_---1LF_0RG0RC_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LA_1RD0RD_0RG0RE_---1RF_0LG0LC_1LA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2839_01 : ~halts (TM_from_str "1RB1RF_1RC1RE_1RD0RB_0RE---_1LF0LG_1LA1LE_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LE_1LD0LB_0LE---_1RF0RG_1RA1RE_1RE0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2839_02 : ~halts (TM_from_str "1RB1RG_0LC---_1RD1LC_0LE0RE_1RF1LG_0RC0RA_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_1LD1RC_0RE0LE_1LF1RG_0LC0LA_0RG0RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2839_03 : ~halts (TM_from_str "1RB1RG_0LC1RC_---0RD_1LE1RA_1LF0LF_1RA0LE_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LC_---0LD_1RE1LA_1RF0RF_1LA0RE_1RC1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2839_04 : ~halts (TM_from_str "1RB1RG_0LC1RF_1LD1LD_1LE0LC_1RF0LD_1RA0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LF_1RD1RD_1RE0RC_1LF0RD_1LA0RA_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2839_05 : ~halts (TM_from_str "1RB1RG_0RC0LB_1RD---_1LE0RA_1LA1RF_0RD1RF_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RB_1LD---_1RE0LA_1RA1LF_0LD1LF_0RD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2839_06 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LC1RD_1LE0LE_1RF0LD_0RA0LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LA_1RC1LD_1RE0RE_1LF0RD_0LA0RA_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2839_07 : ~halts (TM_from_str "1RB1RG_0RC1RF_0RD0LG_1RE0LF_1LF0LE_0RA1LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LF_0LD0RG_1LE0RF_1RF0RE_0LA1RD_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2839_08 : ~halts (TM_from_str "1RB1RG_1LC0LD_1RB0LB_1LD1LE_1LF---_0RA1LC_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_1LB0RB_1RD1RE_1RF---_0LA1RC_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2839_09 : ~halts (TM_from_str "1RB1RG_1LC0LE_1LD0LD_0LE0LC_1RE0RF_1RA---_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1RD0RD_0RE0RC_1LE0LF_1LA---_1LD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2839_10 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LA1LD_1RE---_1LB0LF_0RE1LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RA1RD_1LE---_1RB0RF_0LE1RG_1RF0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2839_11 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LD0LC_1RD0LB_1LF1RA_0LA---_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0RD0RC_1LD0RB_1RF1LA_0RA---_1RG0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2839_12 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RD0LB_0RA1RE_0RF1RG_---0LD_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LD0RB_0LA1LE_0LF1LG_---0RD_0LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2839_13 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RD0LB_0RE1RE_0RF1RG_---0LG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LD0RB_0LE1LE_0LF1LG_---0RG_0LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2839_14 : ~halts (TM_from_str "1RB1RG_1LC1LD_0RE1LA_1LB0LB_1RB1RF_1RG0LC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RD_0LE1RA_1RB0RB_1LB1LF_1LG0RC_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2839_15 : ~halts (TM_from_str "1RB1RG_1LC1LG_1LF1LD_1LE0RA_0LB---_1RG0RB_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RG_1RF1RD_1RE0LA_0RB---_1LG0LB_1RB0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2839_16 : ~halts (TM_from_str "1RB1RG_1LC1RC_1RA0LD_0RE0LF_1LA0LB_0RE1LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LC_1LA0RD_0LE0RF_1RA0RB_0LE1RD_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2839_17 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD0LC_0LE0LF_1RE0RF_1RA0LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1RD0RC_0RE0RF_1LE0LF_1LA0RD_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2839_18 : ~halts (TM_from_str "1RB1RG_1LC1RF_1LD0LC_1LE0RC_0RF0LC_1RD1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LF_1RD0RC_1RE0LC_0LF0RC_1LD1LA_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2839_19 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1LD_0LE1LC_1RF0LD_0RE1RA_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1RD_0RE1RC_1LF0RD_0LE1LA_0RE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2839_20 : ~halts (TM_from_str "1RB1RG_1RC---_1LD1LE_1RG0RE_1LC0RF_1RE0LG_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD1RE_1LG0LE_1RC0LF_1LE0RG_0RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2839_21 : ~halts (TM_from_str "1RB1RG_1RC---_1RD0LC_1RE0LD_1RF0RA_1LG0RG_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1LD0RC_1LE0RD_1LF0LA_1RG0LG_0LB1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2839_22 : ~halts (TM_from_str "1RB1RG_1RC0LD_0RD1RA_1LE0RB_1LF1LD_1LB0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_0LD1LA_1RE0LB_1RF1RD_1RB0LA_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2839_23 : ~halts (TM_from_str "1RB1RG_1RC0LD_1RD0RF_1LE0LB_1LB0LE_1RA1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1LD0LF_1RE0RB_1RB0RE_1LA1LG_0RC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2839_24 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD1RA_1LE0LD_0LF0LB_1RF0RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD1LA_1RE0RD_0RF0RB_1LF0LB_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
