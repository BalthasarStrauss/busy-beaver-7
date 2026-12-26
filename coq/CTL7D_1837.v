(* CTL7D_1837.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1837) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1837_00 : ~halts (TM_from_str "1RB1RC_1LC---_1LD0RA_0RG1LE_1LF0RC_0LA0LG_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1RD0LA_0LG1RE_1RF0LC_0RA0RG_0RE0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1837_01 : ~halts (TM_from_str "1RB1RC_1LC---_1LD1LD_1RE0LF_1RG1RA_1RD0LD_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_1RD1RD_1LE0RF_1LG1LA_1LD0RD_1RF0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1837_02 : ~halts (TM_from_str "1RB1RC_1LC0LE_1RE0LD_1LB1LB_1LF0RA_---0LG_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RE_1LE0RD_1RB1RB_1RF0LA_---0RG_0LC0RA") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1837_03 : ~halts (TM_from_str "1RB1RC_1LC0LF_1RE1LD_0LC0LD_0RF0RG_1RA0RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RF_1LE1RD_0RC0RD_0LF0LG_1LA0LD_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1837_04 : ~halts (TM_from_str "1RB1RC_1LC0RA_1LD0LB_1LE1LF_1LA0LG_1LD0LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1RD0RB_1RE1RF_1RA0RG_1RD0RD_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1837_05 : ~halts (TM_from_str "1RB1RC_1LC0RF_1RA0LD_0LC0LE_1LD0RA_1RE1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1LA0RD_0RC0RE_1RD0LA_1LE1LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1837_06 : ~halts (TM_from_str "1RB1RC_1LC1RF_1RD0LB_0LG0LE_---1LA_0RA0LD_0RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1LD0RB_0RG0RE_---1RA_0LA0RD_0LF1RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1837_07 : ~halts (TM_from_str "1RB1RC_1RC---_1LD0RF_1LE0LD_0LA1LC_1RG1LF_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1RD0LF_1RE0RD_0RA1RC_1LG1RF_0LA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1837_08 : ~halts (TM_from_str "1RB1RC_1RC---_1RD0RA_1LE0RF_1LF0LE_0LA0LG_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1LD0LA_1RE0LF_1RF0RE_0RA0RG_0RG1RC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1837_09 : ~halts (TM_from_str "1RB1RC_1RC0LE_1RD0RB_1LB0RG_1RD1LF_1RG1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RE_1LD0LB_1RB0LG_1LD1RF_1LG1RE_---1LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1837_10 : ~halts (TM_from_str "1RB1RC_1RC0RC_1LD0RE_---1LE_1RG0LF_1LB0LA_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LC_1RD0LE_---1RE_1LG0RF_1RB0RA_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1837_11 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LD0RF_1RA0LE_0RC0LD_1RA1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_1RD0LF_1LA0RE_0LC0RD_1LA1LA_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1837_12 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LD0RF_1RA0LE_1RB0LD_1RA1RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_1RD0LF_1LA0RE_1LB0RD_1LA1LE_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1837_13 : ~halts (TM_from_str "1RB1RC_1RC1LG_0RD0RB_1LE0LB_1RF1LD_---1LB_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1RG_0LD0LB_1RE0RB_1LF1RD_---1RB_0LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1837_14 : ~halts (TM_from_str "1RB1RC_1RC1RB_1LD0RG_1RF0LE_1RB0LD_1RB---_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LB_1RD0LG_1LF0RE_1LB0RD_1LB---_1LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1837_15 : ~halts (TM_from_str "1RB1RC_1RC1RD_0RD0LF_1LE0RE_1LA0LB_0LG0LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC1LD_0LD0RF_1RE0LE_1RA0RB_0RG0RC_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1837_16 : ~halts (TM_from_str "1RB1RD_0LC0LA_1RE0LD_1LB---_0RF1LF_1RG0RC_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0RA_1LE0RD_1RB---_0LF1RF_1LG0LC_1RG1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1837_17 : ~halts (TM_from_str "1RB1RD_0LC0RG_0RG1LD_1LE0LC_0RF1LB_---1RA_1RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LG_0LG1RD_1RE0RC_0LF1RB_---1LA_1LD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1837_18 : ~halts (TM_from_str "1RB1RD_0RC---_1LD1RA_1LE1LF_1RF0LD_1RD0RG_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC---_1RD1LA_1RE1RF_1LF0RD_1LD0LG_1LF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1837_19 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD1RA_1LE0LF_0LA0LD_1RA1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0RC_1RD1LA_1RE0RF_0RA0RD_1LA1RG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1837_20 : ~halts (TM_from_str "1RB1RD_0RC0RA_1RD0LD_1RE1LG_1LF1LB_0LC1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LA_1LD0RD_1LE1RG_1RF1RB_0RC1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1837_21 : ~halts (TM_from_str "1RB1RD_0RC0RF_1LD0RG_0LE0LD_1LA1LE_1LA1RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC0LF_1RD0LG_0RE0RD_1RA1RE_1RA1LB_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1837_22 : ~halts (TM_from_str "1RB1RD_0RC1RF_1LD1LA_0LE0LD_1LB1LC_0RD1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1LF_1RD1RA_0RE0RD_1RB1RC_0LD1LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1837_23 : ~halts (TM_from_str "1RB1RD_1LC0LD_0LD0LB_1RE0LG_0RA0RF_0RG---_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RD_0RD0RB_1LE0RG_0LA0LF_0LG---_0LB1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1837_24 : ~halts (TM_from_str "1RB1RD_1LC0LE_1RG0RA_1LE1RC_1LB1LF_1RE0RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_1LG0LA_1RE1LC_1RB1RF_1LE0LG_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
