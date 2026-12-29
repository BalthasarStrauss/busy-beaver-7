(* CTL7D_6437.v — 16 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6437) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6437_00 : ~halts (TM_from_str "1RB1RD_0RC1LB_1LD1RF_1LE0RG_0LE0LA_1RC0LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RB_1RD1LF_1RE0LG_0RE0RA_1LC0RB_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6437_01 : ~halts (TM_from_str "1RB1RD_0RC1LE_1RD0RF_1LB1RF_0LB0LD_0RA1RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0LC1RE_1LD0LF_1RB1LF_0RB0RD_0LA1LG_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6437_02 : ~halts (TM_from_str "1RB1RD_1LC---_0LC1RA_0RE1LF_1LE1LC_0RG0RF_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_0RC1LA_0LE1RF_1RE1RC_0LG0LF_0LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6437_03 : ~halts (TM_from_str "1RB1RD_1LC1LF_0LC1RA_1LE0LG_0RB0RE_1LA1LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RF_0RC1LA_1RE0RG_0LB0LE_1RA1RD_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6437_04 : ~halts (TM_from_str "1RB1RD_1LC1LG_1LB1RA_0RE0RD_1LF1LB_0LF1LC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RG_1RB1LA_0LE0LD_1RF1RB_0RF1RC_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6437_05 : ~halts (TM_from_str "1RB1RD_1RC0LE_1LC1LA_0RB0RD_0LG0LF_1LG1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RE_1RC1RA_0LB0LD_0RG0RF_1RG1LA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6437_06 : ~halts (TM_from_str "1RB1RE_0LC0LD_1LB1LA_1LG0RE_1RF---_1LC0RF_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RD_1RB1RA_1RG0LE_1LF---_1RC0LF_1LD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6437_07 : ~halts (TM_from_str "1RB1RE_0RC0LD_1RD---_1LD1LA_0RF0RE_0LA0RG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RD_1LD---_1RD1RA_0LF0LE_0RA0LG_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6437_08 : ~halts (TM_from_str "1RB1RF_0LB1RC_1RD0LG_1LE1LA_---0LB_0RC0RF_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RB1LC_1LD0RG_1RE1RA_---0RB_0LC0LF_1RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6437_09 : ~halts (TM_from_str "1RB1RF_0LC---_1LF1LD_1LE0LG_1RA1LC_0RE0RF_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1RF1RD_1RE0RG_1LA1RC_0LE0LF_0RG0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6437_10 : ~halts (TM_from_str "1RB1RF_0RC1RG_1LD0RF_1LE0RD_1LG1RC_---1RE_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LG_1RD0LF_1RE0LD_1RG1LC_---1LE_0RE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6437_11 : ~halts (TM_from_str "1RB1RF_1LC0LF_1LG1LD_1LE0LD_1RE1LB_0RA1RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RF_1RG1RD_1RE0RD_1LE1RB_0LA1LC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6437_12 : ~halts (TM_from_str "1RB1RF_1LC1LG_0LB1RD_1RE1LD_---0RA_1LB0RF_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RG_0RB1LD_1LE1RD_---0LA_1RB0LF_1LA1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6437_13 : ~halts (TM_from_str "1RB1RF_1LC1RA_0RD0LC_1RE0LD_1RA0RE_1LD1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_0LD0RC_1LE0RD_1LA0LE_1RD1RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6437_14 : ~halts (TM_from_str "1RB1RG_0LC0RF_---1LD_1LE0LD_1RE0LB_1RA1RG_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LF_---1RD_1RE0RD_1LE0RB_1LA1LG_1RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6437_15 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LB0LD_1RD1RA_0RF1RA_1LB0RF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0RB0RD_1LD1LA_0LF1LA_1RB0LF_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
