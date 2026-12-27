(* CTL7D_6015.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6015) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6015_00 : ~halts (TM_from_str "1RB0RC_1RC0LE_0LD1RB_---1LB_0RF1LG_0LB1RA_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RE_0RD1LB_---1RB_0LF1RG_0RB1LA_1RF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6015_01 : ~halts (TM_from_str "1RB0RC_1RC0LF_0RD---_1LE0RE_0LB0LG_1LG0LC_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RF_0LD---_1RE0LE_0RB0RG_1RG0RC_0LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6015_02 : ~halts (TM_from_str "1RB0RC_1RC1LG_1LD1RC_1RE1LE_0RA1LF_0LB0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RG_1RD1LC_1LE1RE_0LA1RF_0RB0RD_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6015_03 : ~halts (TM_from_str "1RB0RD_0LB1RC_1RD---_1RE0RG_1LF0RD_1LE0LB_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RB1LC_1LD---_1LE0LG_1RF0LD_1RE0RB_0LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6015_04 : ~halts (TM_from_str "1RB0RD_1LB1RC_1LF1RD_0RE1LA_1RC---_0RA0LG_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RB1LC_1RF1LD_0LE1RA_1LC---_0LA0RG_0RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6015_05 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RB0RE_0RF0RA_1LG0RD_1LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LB0LE_0LF0LA_1RG0LD_1RF1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6015_06 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RE0LD_0RF0RB_1LD0RG_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LE0RD_0LF0LB_1RD0LG_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6015_07 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_0RE0RG_0RB0RF_1LF0RD_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_0LE0LG_0LB0LF_1RF0LD_0LD0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6015_08 : ~halts (TM_from_str "1RB0RD_1LC---_1RB0RA_1LE1RF_0LF0LG_1RD1RC_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1LB0LA_1RE1LF_0RF0RG_1LD1LC_0LF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6015_09 : ~halts (TM_from_str "1RB0RD_1LC---_1RD0LC_0RE1RG_1LF1RA_0LD1RF_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1LD0RC_0LE1LG_1RF1LA_0RD1LF_1RC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6015_10 : ~halts (TM_from_str "1RB0RD_1LC0RD_0LC1RA_1RE0RF_1LB---_0RB0RG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LD_0RC1LA_1LE0LF_1RB---_0LB0LG_1RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6015_11 : ~halts (TM_from_str "1RB0RD_1LC0RE_0LC1RA_0RB0LE_1LF---_0LF0RG_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_0RC1LA_0LB0RE_1RF---_0RF0LG_0LG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6015_12 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LC1RA_1LE---_1RF0RB_1LG0RE_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_0RC1LA_1RE---_1LF0LB_1RG0LE_1RF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6015_13 : ~halts (TM_from_str "1RB0RD_1LC1LE_0LC1RA_0RB1LC_---1LF_1LA0RG_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_0RC1LA_0LB1RC_---1RF_1RA0LG_0LD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6015_14 : ~halts (TM_from_str "1RB0RD_1LC1LE_0LD0LC_0RE1LF_0RA1RE_---1LG_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_0RD0RC_0LE1RF_0LA1LE_---1RG_1LC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6015_15 : ~halts (TM_from_str "1RB0RD_1LC1RB_1RE1LA_1RC1RD_1LF0LG_---1LG_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LB_1LE1RA_1LC1LD_1RF0RG_---1RG_0LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6015_16 : ~halts (TM_from_str "1RB0RD_1LC1RE_0RA0LB_0RE1RD_0LC1LF_1LG---_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_0LA0RB_0LE1LD_0RC1RF_1RG---_1LD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6015_17 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LA0LC_0RE1RE_0LF1RD_1LC0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LF_1RA0RC_0LE1LE_0RF1LD_1RC0LG_1RF---") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6015_18 : ~halts (TM_from_str "1RB0RD_1RC1RA_1RD1RG_1LE1RA_0LF1LF_0RA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LA_1LD1LG_1RE1LA_0RF1RF_0LA0RE_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6015_19 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RD_0RB1LE_1LA1LG_1LC1RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LD_0LB1RE_1RA1RG_1RC1LB_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6015_20 : ~halts (TM_from_str "1RB0RE_0LC1RA_0LF1LD_0RB0LE_1LD1LC_0RG1LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LA_0RF1RD_0LB0RE_1RD1RC_0LG1RB_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6015_21 : ~halts (TM_from_str "1RB0RE_0LC1RA_1RE0LD_0RB1LG_0LF1RC_---1LC_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LA_1LE0RD_0LB1RG_0RF1LC_---1RC_1RB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6015_22 : ~halts (TM_from_str "1RB0RE_0RC0RE_1LD0RB_0LD1RA_1LF0RG_0LE1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LE_1RD0LB_0RD1LA_1RF0LG_0RE1RD_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6015_23 : ~halts (TM_from_str "1RB0RE_0RC1LG_1LD1RC_0LA1LF_0RC---_0LE0LB_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RG_1RD1LC_0RA1RF_0LC---_0RE0RB_1LC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6015_24 : ~halts (TM_from_str "1RB0RE_0RC1RA_1RD---_0LE0LG_1RF0LE_1LD1LF_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LA_1LD---_0RE0RG_1LF0RE_1RD1RF_0LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
