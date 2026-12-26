(* CTL7D_2208.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2208) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2208_00 : ~halts (TM_from_str "1RB1RG_1RC1RD_0RD---_0LE0LD_1LF1LE_0RA0LB_1RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LD_0LD---_0RE0RD_1RF1RE_0LA0RB_1LF0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2208_01 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LD---_1RE0LE_1LF0RA_1LA1LF_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LD_1RD---_1LE0RE_1RF0LA_1RA1RF_1RF0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2208_02 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LD0LE_1RA0LC_1RF1LC_1LD---_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LD_1RD0RE_1LA0RC_1LF1RC_1RD---_0LB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2208_03 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LD0LF_0RB0LE_1LD1LF_0RD0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LD_1RD0RF_0LB0RE_1RD1RF_0LD0RA_0LA---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2208_04 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LD0RA_1RC0LE_0RA0LF_1LD0LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LD_1RD0LA_1LC0RE_0LA0RF_1RD0RA_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2208_05 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LD0RA_1RC0LE_0RA0LF_1LD0LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LD_1RD0LA_1LC0RE_0LA0RF_1RD0RA_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2208_06 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LD1LE_1LF0LE_0LC0RA_0RB0LC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LD_1RD1RE_1RF0RE_0RC0LA_0LB0RC_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2208_07 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LD1LE_1LF0LE_0LC0RA_0RB0RC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LD_1RD1RE_1RF0RE_0RC0LA_0LB0LC_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2208_08 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LD1LE_1LF0LE_0LC0RA_0RB0RC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LD_1RD1RE_1RF0RE_0RC0LA_0LB0LC_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2208_09 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LD1RB_1LE0LE_1LF0LD_1RF0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LD_1RD1LB_1RE0RE_1RF0RD_1LF0LA_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2208_10 : ~halts (TM_from_str "1RB1RG_1RC1RD_1RD0LF_1RE0RC_1LF0RA_1LC0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LD_1LD0RF_1LE0LC_1RF0LA_1RC0RC_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2208_11 : ~halts (TM_from_str "1RB1RG_1RC1RD_1RD0LF_1RE0RC_1LF0RA_1LC0LC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LD_1LD0RF_1LE0LC_1RF0LA_1RC0RC_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2208_12 : ~halts (TM_from_str "1RB1RG_1RC1RD_1RD0LF_1RE0RC_1LF0RA_1LC0LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LD_1LD0RF_1LE0LC_1RF0LA_1RC0RC_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2208_13 : ~halts (TM_from_str "1RB1RG_1RC1RD_1RD1RC_1LE0RA_1RG0LF_1LC0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LD_1LD1LC_1RE0LA_1LG0RF_1RC0RE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2208_14 : ~halts (TM_from_str "1RB1RG_1RC1RE_0LD1RE_1LF0RE_1LC0RF_1RA0LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LE_0RD1LE_1RF0LE_1RC0LF_1LA0RF_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2208_15 : ~halts (TM_from_str "1RB1RG_1RC1RE_1LD0LC_1LF1LE_---0LD_0RA1LC_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LE_1RD0RC_1RF1RE_---0RD_0LA1RC_1LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2208_16 : ~halts (TM_from_str "1RB1RG_1RC1RE_1LD0RF_1RA0LE_0RA0LD_1LG1RC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LE_1RD0LF_1LA0RE_0LA0RD_1RG1LC_0RE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2208_17 : ~halts (TM_from_str "1RB1RG_1RC1RE_1LD1LC_1LA0LD_0RD0RF_1RA0LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LE_1RD1RC_1RA0RD_0LD0LF_1LA0RC_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2208_18 : ~halts (TM_from_str "1RB1RG_1RC1RE_1LD1LE_1RA0LC_1RF0RD_0LF1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LE_1RD1RE_1LA0RC_1LF0LD_0RF1LA_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2208_19 : ~halts (TM_from_str "1RB1RG_1RC1RE_1LD1RA_1LA0LD_0RF---_0LF0RB_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LE_1RD1LA_1RA0RD_0LF---_0RF0LB_0RB0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2208_20 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD---_1LE1LF_0RA0LD_0RB1LD_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LE_1LD---_1RE1RF_0LA0RD_0LB1RD_1LE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2208_21 : ~halts (TM_from_str "1RB1RG_1RC1RE_1RD1LD_1RE0LF_1LC0RA_0LB0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LE_1LD1RD_1LE0RF_1RC0LA_0RB0RD_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2208_22 : ~halts (TM_from_str "1RB1RG_1RC1RF_0LC0LD_1LC0LE_1LA0RE_0RG---_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_0RC0RD_1RC0RE_1RA0LE_0LG---_1LD0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2208_23 : ~halts (TM_from_str "1RB1RG_1RC1RF_0LD0LA_0LF0RE_1LC1LB_1RA0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_0RD0RA_0RF0LE_1RC1RB_1LA0RE_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2208_24 : ~halts (TM_from_str "1RB1RG_1RC1RF_0LD0LD_0LE1LD_0RA1LE_---0RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LF_0RD0RD_0RE1RD_0LA1RE_---0LG_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
