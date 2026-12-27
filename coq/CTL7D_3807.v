(* CTL7D_3807.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3807) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3807_00 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD0RG_---0LE_1LB1LF_0RD0LE_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LE_1RD0LG_---0RE_1RB1RF_0LD0RE_0RA0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3807_01 : ~halts (TM_from_str "1RB1RF_1RC1LD_1LB---_1RE0LB_1RG0RA_0LG1RE_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RD_1RB---_1LE0RB_1LG0LA_0RG1LE_1RF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3807_02 : ~halts (TM_from_str "1RB1RF_1RC1LG_1RD---_1LE0RF_0LG0LD_1LD1RG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RG_1LD---_1RE0LF_0RG0RD_1RD1LG_1LA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3807_03 : ~halts (TM_from_str "1RB1RF_1RC1RE_1LD1LC_0RB0LD_---0RA_1RG1RA_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LE_1RD1RC_0LB0RD_---0LA_1LG1LA_1LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3807_04 : ~halts (TM_from_str "1RB1RF_1RC1RG_1LD0RC_0LF1LE_1LB0LA_0RB0LD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LG_1RD0LC_0RF1RE_1RB0RA_0LB0RD_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3807_05 : ~halts (TM_from_str "1RB1RG_0LC---_---1LD_1LE0LD_1RF1LE_1RA1LF_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_---1RD_1RE0RD_1LF1RE_1LA1RF_1LF0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3807_06 : ~halts (TM_from_str "1RB1RG_0LC---_1RC0RD_1RE1RA_1LF1LE_0LC0LF_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC---_1LC0LD_1LE1LA_1RF1RE_0RC0RF_1LD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3807_07 : ~halts (TM_from_str "1RB1RG_0LC0LD_1LE0LD_1LB1LC_0RF---_1RD0RG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RD_1RE0RD_1RB1RC_0LF---_1LD0LG_1LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3807_08 : ~halts (TM_from_str "1RB1RG_0LC0LD_1RD0LC_1LE0RG_---1LF_1RG1LB_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RD_1LD0RC_1RE0LG_---1RF_1LG1RB_1RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3807_09 : ~halts (TM_from_str "1RB1RG_0LC0LE_1RA1LD_0LB1LB_1LE1LF_---1LC_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RE_1LA1RD_0RB1RB_1RE1RF_---1RC_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3807_10 : ~halts (TM_from_str "1RB1RG_0LC0RD_1RF1LD_1LE1LC_1LF0RD_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LD_1LF1RD_1RE1RC_1RF0LD_1LG0RC_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3807_11 : ~halts (TM_from_str "1RB1RG_0LC1LF_1RD0LD_1LE1LD_1LA0LA_---0RG_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1RF_1LD0RD_1RE1RD_1RA0RA_---0LG_0LC1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3807_12 : ~halts (TM_from_str "1RB1RG_0LC1RE_1LA1LD_0LC0LA_1RF1LA_---0RA_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LE_1RA1RD_0RC0RA_1LF1RA_---0LA_1RC0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_3807_13 : ~halts (TM_from_str "1RB1RG_0RC---_1LB0LD_1RE0LE_1RF1LG_0LA0RF_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1RB0RD_1LE0RE_1LF1RG_0RA0LF_1RC0RE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3807_14 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LC0LD_1RE0LE_1LF1LD_1RG1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LB_1RC0RD_1LE0RE_1RF1RD_1LG1RE_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3807_15 : ~halts (TM_from_str "1RB1RG_0RC1LB_1RD1RA_1LE0LD_0RB0RF_---0LG_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RB_1LD1LA_1RE0RD_0LB0LF_---0RG_1RD1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3807_16 : ~halts (TM_from_str "1RB1RG_1LB0LC_1LD1LF_1RE1RA_---0RA_1LE0LC_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB0RC_1RD1RF_1LE1LA_---0LA_1RE0RC_0LB0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3807_17 : ~halts (TM_from_str "1RB1RG_1LC0LA_---0LD_1RE0LE_1RF1LC_1LB0LG_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_---0RD_1LE0RE_1LF1RC_1RB0RG_1RG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3807_18 : ~halts (TM_from_str "1RB1RG_1LC0LA_1RG0LD_1RE0LE_0RF1LC_0LC1RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_1LG0RD_1LE0RE_0LF1RC_0RC1LE_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3807_19 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RD1RC_1LE0RA_1RG0LF_1LC0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1LD1LC_1RE0LA_1LG0RF_1RC0RE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3807_20 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RD1RC_1LE0RA_1RG0LF_1LC0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1LD1LC_1RE0LA_1LG0RF_1RC0RE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3807_21 : ~halts (TM_from_str "1RB1RG_1LC0LE_0RA1RD_1LF0LB_1RF1LG_1LD0RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_0LA1LD_1RF0RB_1LF1RG_1RD0LC_1LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3807_22 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LA0LD_1LE---_1LF0LB_1LC1LE_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RA0RD_1RE---_1RF0RB_1RC1RE_1RF0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3807_23 : ~halts (TM_from_str "1RB1RG_1LC0RC_1LD0LD_1RE0LC_1RF0RD_1RA0RC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LC_1RD0RD_1LE0RC_1LF0LD_1LA0LC_1RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3807_24 : ~halts (TM_from_str "1RB1RG_1LC0RD_0LD1LC_0RA0LE_1RF0LB_0LA0RC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LD_0RD1RC_0LA0RE_1LF0RB_0RA0LC_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
