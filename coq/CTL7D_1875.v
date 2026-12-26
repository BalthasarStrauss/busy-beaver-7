(* CTL7D_1875.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1875) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1875_00 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RD1LA_1LE0LD_1LF0LD_1LA0LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_0LD1RA_1RE0RD_1RF0RD_1RA0RE_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1875_01 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RD1LA_1RE1RB_1LE1RF_---1RA_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1LD1RA_1LE1LB_1RE1LF_---1LA_0RD0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1875_02 : ~halts (TM_from_str "1RB0LG_1LC0RC_1RE1LD_1RB0LG_1RF1RB_1RA---_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1LE1RD_1LB0RG_1LF1LB_1LA---_0RE0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1875_03 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LE0LD_0RB1LA_1RF---_1LD1RF_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_0RE0RD_0LB1RA_1LF---_1RD1LF_1RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1875_04 : ~halts (TM_from_str "1RB0LG_1LC0RE_---0LD_0LE0LC_1LA1RF_1RA1RF_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_---0RD_0RE0RC_1RA1LF_1LA1LF_1RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1875_05 : ~halts (TM_from_str "1RB0LG_1LC0RE_0LF1LD_1LA1LC_0RB1LA_0RG---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_0RF1RD_1RA1RC_0LB1RA_0LG---_1RD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1875_06 : ~halts (TM_from_str "1RB0LG_1LC1LA_---0LD_1RE0LE_0RF1LC_1LA1RE_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RA_---0RD_1LE0RE_0LF1RC_1RA1LE_1LB1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1875_07 : ~halts (TM_from_str "1RB0LG_1LC1LF_1LD0LD_1RE0RG_0RB1LA_1RC---_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1RF_1RD0RD_1LE0LG_0LB1RA_1LC---_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1875_08 : ~halts (TM_from_str "1RB0LG_1LC1RG_1LD0LC_1RD0LE_0RA1RF_0RA---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LG_1RD0RC_1LD0RE_0LA1LF_0LA---_1LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1875_09 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RE_0LA1LC_0LA0RF_0RB1RE_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD0LE_0RA1RC_0RA0LF_0LB1LE_1RD0LF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1875_10 : ~halts (TM_from_str "1RB0LG_1RC---_1LD0RE_1LE0LC_1RF1LE_1RD1LA_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD0LE_1RE0RC_1LF1RE_1LD1RA_1LF0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1875_11 : ~halts (TM_from_str "1RB0LG_1RC---_1LD1LA_1RE1LD_1RF0RD_1LA1LF_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1RD1RA_1LE1RD_1LF0LD_1RA1RF_1RD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1875_12 : ~halts (TM_from_str "1RB0LG_1RC0LA_0LD0RA_1LG0RE_1RF---_1RD1RA_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_0RD0LA_1RG0LE_1LF---_1LD1LA_1LA1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1875_13 : ~halts (TM_from_str "1RB0LG_1RC0RA_0LD---_1LF1RE_0RD0RA_1LG0LG_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0RD---_1RF1LE_0LD0LA_1RG0RG_1LE0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1875_14 : ~halts (TM_from_str "1RB0LG_1RC0RA_0LD0LE_1LA0RE_0RF0RC_1RD0LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0RD0RE_1RA0LE_0LF0LC_1LD0RB_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1875_15 : ~halts (TM_from_str "1RB0LG_1RC0RA_0RD0RF_1LE---_0LF0LA_1LA0RG_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_0LD0LF_1RE---_0RF0RA_1RA0LG_1RE1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1875_16 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1LA_0RA0LE_0LD1LF_0LD---_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1RA_0LA0RE_0RD1RF_0RD---_0RC1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1875_17 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0LE_1RE0LC_0LD0LB_1RA---_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0RE_1LE0RC_0RD0RB_1LA---_0RD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1875_18 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD1RB_1RC1LE_0LA0LD_1RB1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD1LB_1LC1RE_0RA0RD_1LB1LA_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1875_19 : ~halts (TM_from_str "1RB0LG_1RC1LA_1LD0RB_0RE0RD_1LF1RC_0LF1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RA_1RD0LB_0LE0LD_1RF1LC_0RF1LG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1875_20 : ~halts (TM_from_str "1RB0LG_1RC1LD_1LB---_1LE0LB_0RF1LA_0LB1RG_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RD_1RB---_1RE0RB_0LF1RA_0RB1LG_1RB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1875_21 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RA_0LG0LE_---1LF_0LD1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0LA_0RG0RE_---1RF_0RD1RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1875_22 : ~halts (TM_from_str "1RB0LG_1RC1RD_0LD---_0LF0RE_1LF1RB_1LA0RA_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LD_0RD---_0RF0LE_1RF1LB_1RA0LA_0LD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1875_23 : ~halts (TM_from_str "1RB0LG_1RC1RE_0LD---_1LA1LB_1LD0RF_1LD1RB_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_0RD---_1RA1RB_1RD0LF_1RD1LB_0LC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1875_24 : ~halts (TM_from_str "1RB0LG_1RC1RE_1LD0LF_1RF0LB_1RD---_1LG0RA_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LE_1RD0RF_1LF0RB_1LD---_1RG0LA_1LF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
