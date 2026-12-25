(* CTL7D_798.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 798) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_798_00 : ~halts (TM_from_str "1RB0RG_1LC1LB_1RF1LD_1LE1LD_0LB0RD_0RG1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_1LF1RD_1RE1RD_0RB0LD_0LG1LF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_798_01 : ~halts (TM_from_str "1RB0RG_1LC1LB_1RF1RD_1LE1LD_0LB0RD_0RG1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_1LF1LD_1RE1RD_0RB0LD_0LG1LF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_798_02 : ~halts (TM_from_str "1RB0RG_1LC1LB_1RF1RD_1LE1LD_0LB1LE_1LG1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_1LF1LD_1RE1RD_0RB1RE_1RG1LF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_798_03 : ~halts (TM_from_str "1RB0RG_1LC1LB_1RF1RD_1RE1LD_0LB1LE_1LG1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_1LF1LD_1LE1RD_0RB1RE_1RG1LF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_798_04 : ~halts (TM_from_str "1RB0RG_1LC1LC_1RE1LD_0RE0LB_0RF0LC_1RA1RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RC_1LE1RD_0LE0RB_0LF0RC_1LA1LD_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_798_05 : ~halts (TM_from_str "1RB0RG_1LC1LC_1RE1LD_0RE0LB_0RF0LC_1RA1RD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RC_1LE1RD_0LE0RB_0LF0RC_1LA1LD_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_798_06 : ~halts (TM_from_str "1RB0RG_1LC1LD_---0RB_0LE0LA_1RF0LF_0RG1LC_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RD_---0LB_0RE0RA_1LF0RF_0LG1RC_1RA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_798_07 : ~halts (TM_from_str "1RB0RG_1LC1LD_0LD0LB_1LE1LC_1RF1RB_---1RG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RD_0RD0RB_1RE1RC_1LF1LB_---1LG_1LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_798_08 : ~halts (TM_from_str "1RB0RG_1LC1LD_0LD1LB_0LE0RF_1LA1LD_0LA1RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RD_0RD1RB_0RE0LF_1RA1RD_0RA1LA_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_798_09 : ~halts (TM_from_str "1RB0RG_1LC1LD_1LA1RB_1LC1RE_0RD1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RD_1RA1LB_1RC1LE_0LD1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_798_10 : ~halts (TM_from_str "1RB0RG_1LC1LD_1LD0LC_0LE1RC_0RF0LB_1RA---_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RD_1RD0RC_0RE1LC_0LF0RB_1LA---_0LD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_798_11 : ~halts (TM_from_str "1RB0RG_1LC1LD_1LD1LC_1RE1RF_0RF1RE_1RA0LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RD_1RD1RC_1LE1LF_0LF1LE_1LA0RB_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_798_12 : ~halts (TM_from_str "1RB0RG_1LC1LD_1LF1LA_0RE0LD_0LB---_1RG1LB_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RD_1RF1RA_0LE0RD_0RB---_1LG1RB_1LC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_798_13 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RC0LB_0LC1RE_0RA1RF_0LD---_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RD_1LC0RB_0RC1LE_0LA1LF_0RD---_1RF1RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_798_14 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RC0LD_0LB0RE_0LF1RF_1LA---_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RD_1LC0RD_0RB0LE_0RF1LF_1RA---_1RD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_798_15 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RC1RB_---1LE_1LF1RA_0LC0LF_1RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RD_1LC1LB_---1RE_1RF1LA_0RC0RF_1LD1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_798_16 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RD0LD_0LB0RE_0LF1RF_1LA---_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RD_1LD0RD_0RB0LE_0RF1LF_1RA---_1RD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_798_17 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RE0RB_0LB1LD_1RA1LF_---1LE_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RD_1LE0LB_0RB1RD_1LA1RF_---1RE_1LC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_798_18 : ~halts (TM_from_str "1RB0RG_1LC1LE_0LD1LB_1RA0LB_0LA0RF_---0RD_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RE_0RD1RB_1LA0RB_0RA0LF_---0LD_0RE1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_798_19 : ~halts (TM_from_str "1RB0RG_1LC1LE_0LE0LD_1LE0LC_1RF0RD_1RA0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RE_0RE0RD_1RE0RC_1LF0LD_1LA0LE_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_798_20 : ~halts (TM_from_str "1RB0RG_1LC1LE_0RD0LB_0RF0LE_1LD1LB_1RA1RD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RE_0LD0RB_0LF0RE_1RD1RB_1LA1LD_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_798_21 : ~halts (TM_from_str "1RB0RG_1LC1LE_0RD0LB_0RF0LE_1LD1LB_1RA1RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RE_0LD0RB_0LF0RE_1RD1RB_1LA1LD_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_798_22 : ~halts (TM_from_str "1RB0RG_1LC1LE_0RD0LB_1LA1RC_0LC1RF_0RC0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RE_0LD0RB_1RA1LC_0RC1LF_0LC0LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_798_23 : ~halts (TM_from_str "1RB0RG_1LC1LE_0RD0LB_1RA1RC_1LF---_0RC0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RE_0LD0RB_1LA1LC_1RF---_0LC0RE_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_798_24 : ~halts (TM_from_str "1RB0RG_1LC1LE_0RD0LB_1RA1RC_1LF---_0RC0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RE_0LD0RB_1LA1LC_1RF---_0LC0RE_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
