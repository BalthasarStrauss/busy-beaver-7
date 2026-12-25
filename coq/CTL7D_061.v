(* CTL7D_061.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 61) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_00 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD0LG_0LE0LF_0RA1RC_0RE0LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_1RD0RG_0RE0RF_0LA1LC_0LE0RC_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_01 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD1LG_1LE0LG_0RF1LA_1LD0RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LF_1RD1RG_1RE0RG_0LF1RA_1RD0LE_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_02 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD---_1LE1LD_1LA1LF_0RA1RG_0RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LG_1RD---_1RE1RD_1RA1RF_0LA1LG_0LF0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_03 : ~halts (TM_from_str "1RB0LC_1LA0RA_0RD1LE_1RD1RA_1LG1LF_1RB1LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LA_0LD1RE_1LD1LA_1RG1RF_1LB1RD_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_04 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD0LA_0RE0LG_1RE1RF_1RB---_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD0RA_0LE0RG_1LE1LF_1LB---_1RA1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_05 : ~halts (TM_from_str "1RB0LC_1LA0RG_1RD0LA_0RE0RD_1RF1RC_1LF1RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LG_1LD0RA_0LE0LD_1LF1LC_1RF1LA_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_06 : ~halts (TM_from_str "1RB0LC_1LA1LB_0LD0LA_1RD0RE_1RB1RF_---1RG_1LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RB_0RD0RA_1LD0LE_1LB1LF_---1LG_1RE1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_07 : ~halts (TM_from_str "1RB0LC_1LA1RD_0LB0LD_1RE1RB_0LF1RF_1LB0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_0RB0RD_1LE1LB_0RF1LF_1RB0LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_08 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1RG_0LB1LC_0RF1RB_---0RG_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD1LG_0RB1RC_0LF1LB_---0LG_1RA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_09 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD---_1LE1LD_1LA1LG_0RG0LB_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD---_1RE1RD_1RA1RG_0LG0RB_0LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_10 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD1LE_0RE0RG_0LG1RA_0RD---_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD1RE_0LE0LG_0RG1LA_0LD---_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_11 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0LA_0RE0LB_1RE1RA_0RG---_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1LD0RA_0LE0RB_1LE1LA_0LG---_1RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_12 : ~halts (TM_from_str "1RB0LC_1LC0LD_1RA1RD_0LE1LB_0LC1RF_0RE0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RD_1LA1LD_0RE1RB_0RC1LF_0LE0LG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_061_13 : ~halts (TM_from_str "1RB0LC_1LC0RA_1RA1LD_0LE1RE_1RF0LG_0RA1LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1LA1RD_0RE1LE_1LF0RG_0LA1RF_---0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_061_14 : ~halts (TM_from_str "1RB0LC_1LC0RA_1RF1LD_0LE0LG_0LC1LB_1RA---_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1LF1RD_0RE0RG_0RC1RB_1LA---_0LA1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_061_15 : ~halts (TM_from_str "1RB0LC_1LC0RA_1RG1LD_0LE0LF_1LF1LB_0RA1LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1LG1RD_0RE0RF_1RF1RB_0LA1RF_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_16 : ~halts (TM_from_str "1RB0LC_1LC1LE_1LA0RD_1RF1RC_1LC0LA_1LB0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RE_1RA0LD_1LF1LC_1RC0RA_1RB0LG_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_17 : ~halts (TM_from_str "1RB0LC_1LC1RA_0LG1LD_1LA1LE_1LF1RE_0RE0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LA_0RG1RD_1RA1RE_1RF1LE_0LE0LG_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_18 : ~halts (TM_from_str "1RB0LC_1LC1RG_1RD0LB_0RE0LD_0RF1RB_1RA---_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LG_1LD0RB_0LE0RD_0LF1LB_1LA---_0LE1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_19 : ~halts (TM_from_str "1RB0LC_1RC---_0LD0LD_1RF0LE_1LA1LF_1RG1LF_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_0RD0RD_1LF0RE_1RA1RF_1LG1RF_1RD0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_20 : ~halts (TM_from_str "1RB0LC_1RC---_1LD1RF_0LE0LA_1LF0LG_0RC0RA_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD1LF_0RE0RA_1RF0RG_0LC0LA_0LC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_21 : ~halts (TM_from_str "1RB0LC_1RC---_1LD1RG_0LE0LA_1RF0LF_0RC0LD_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD1LG_0RE0RA_1LF0RF_0LC0RD_0LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_22 : ~halts (TM_from_str "1RB0LC_1RC0LA_1LD---_1LD0LE_1RF1LE_0RG0RD_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RA_1RD---_1RD0RE_1LF1RE_0LG0LD_1LB1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_23 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1RF_0LA1LE_0LD0RA_1RG---_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD1LF_0RA1RE_0RD0LA_1LG---_1LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_061_24 : ~halts (TM_from_str "1RB0LC_1RC0RA_1RD0LF_0RE0RG_1LE1RA_1LA0LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1LD0RF_0LE0LG_1RE1LA_1RA0RC_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
