(* CTL7D_754.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 754) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_754_00 : ~halts (TM_from_str "1RB0RG_0LC0LA_---1LD_1LE1LD_0RF0LB_0RG1RF_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RA_---1RD_1RE1RD_0LF0RB_0LG1LF_1LA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_754_01 : ~halts (TM_from_str "1RB0RG_0LC0LA_---1LD_1LE1LD_0RF0LB_0RG1RF_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RA_---1RD_1RE1RD_0LF0RB_0LG1LF_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_754_02 : ~halts (TM_from_str "1RB0RG_0LC0LA_---1LD_1LE1LD_0RF0LB_1LG1RF_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RA_---1RD_1RE1RD_0LF0RB_1RG1LF_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_754_03 : ~halts (TM_from_str "1RB0RG_0LC0LA_1RE0RD_0LB0RG_1RF0RC_1LB0RC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RA_1LE0LD_0RB0LG_1LF0LC_1RB0LC_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_754_04 : ~halts (TM_from_str "1RB0RG_0LC0LB_1LD0RD_0RE0LF_1RC1RA_1LC0LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RB_1RD0LD_0LE0RF_1LC1LA_1RC0RF_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_754_05 : ~halts (TM_from_str "1RB0RG_0LC0LB_1RF1LD_1RC1LE_1RB1LG_1RD1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RB_1LF1RD_1LC1RE_1LB1RG_1LD1LA_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_754_06 : ~halts (TM_from_str "1RB0RG_0LC0LC_1LE0RD_1LC0RF_1RD0LB_1RA1RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RC_1RE0LD_1RC0LF_1LD0RB_1LA1LE_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_754_07 : ~halts (TM_from_str "1RB0RG_0LC0LD_---1RD_1LE1RF_0LA1LA_0RD0LC_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RD_---1LD_1RE1LF_0RA1RA_0LD0RC_0RF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_754_08 : ~halts (TM_from_str "1RB0RG_0LC0LD_1LF1LA_---0LE_1LF1LB_0RG1LE_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RD_1RF1RA_---0RE_1RF1RB_0LG1RE_1LC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_754_09 : ~halts (TM_from_str "1RB0RG_0LC0LD_1LF1LA_---0LE_1LF1LB_1RC1LE_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RD_1RF1RA_---0RE_1RF1RB_1LC1RE_1LC1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_754_10 : ~halts (TM_from_str "1RB0RG_0LC0LD_1RE0LD_0RC1LB_1RA1RF_1LG---_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RD_1LE0RD_0LC1RB_1LA1LF_1RG---_0RC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_754_11 : ~halts (TM_from_str "1RB0RG_0LC0LD_1RE0LD_1RC0RE_1LB0RF_1RA0RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RD_1LE0RD_1LC0LE_1RB0LF_1LA0LB_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_754_12 : ~halts (TM_from_str "1RB0RG_0LC0LD_1RE0LD_1RC0RE_1LB0RF_1RA0RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RD_1LE0RD_1LC0LE_1RB0LF_1LA0LB_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_754_13 : ~halts (TM_from_str "1RB0RG_0LC0LE_0LF1RD_1LB1RB_1LD0RF_1RG---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RE_0RF1LD_1RB1LB_1RD0LF_1LG---_1LA0RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_754_14 : ~halts (TM_from_str "1RB0RG_0LC0LE_0RF1RD_1LB0RB_1LD0RF_1RE0RA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RE_0LF1LD_1RB0LB_1RD0LF_1LE0LA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_754_15 : ~halts (TM_from_str "1RB0RG_0LC0LE_1RA1LD_1RC1LB_0LD0LF_1RA1LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RE_1LA1RD_1LC1RB_0RD0RF_1LA1RE_0LF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_754_16 : ~halts (TM_from_str "1RB0RG_0LC0LE_1RC1RD_1LE---_0LF0LB_1RF1LA_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RE_1LC1LD_1RE---_0RF0RB_1LF1RA_1RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_754_17 : ~halts (TM_from_str "1RB0RG_0LC0LE_1RC1RD_1LE0RD_1RA0LF_1LB0LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RE_1LC1LD_1RE0LD_1LA0RF_1RB0RB_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_754_18 : ~halts (TM_from_str "1RB0RG_0LC0LE_1RE1LD_1LC0LE_1LF0LD_1RA1RF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RE_1LE1RD_1RC0RE_1RF0RD_1LA1LF_0LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_754_19 : ~halts (TM_from_str "1RB0RG_0LC0LF_1RE0LD_1RA1LC_1LD0RF_1RD1RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RF_1LE0RD_1LA1RC_1RD0LF_1LD1LC_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_754_20 : ~halts (TM_from_str "1RB0RG_0LC0RA_---1LD_1LE0LB_1LF0LD_0RG0LE_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LA_---1RD_1RE0RB_1RF0RD_0LG0RE_1LF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_754_21 : ~halts (TM_from_str "1RB0RG_0LC0RA_0LA1RD_1LE---_0LF0LF_1LA0LD_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LA_0RA1LD_1RE---_0RF0RF_1RA0RD_1RB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_754_22 : ~halts (TM_from_str "1RB0RG_0LC0RA_1LA1LD_0LE---_1LB0RF_1LD0LA_0RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LA_1RA1RD_0RE---_1RB0LF_1RD0RA_0LE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_754_23 : ~halts (TM_from_str "1RB0RG_0LC0RA_1RA1RD_1RE1LF_1LF1RD_1LC0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LA_1LA1LD_1LE1RF_1RF1LD_1RC0RF_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_754_24 : ~halts (TM_from_str "1RB0RG_0LC0RA_1RD0RC_1LE0LD_1LG0LF_1LD---_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LA_1LD0LC_1RE0RD_1RG0RF_1RD---_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
