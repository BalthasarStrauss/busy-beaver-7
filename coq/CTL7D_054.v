(* CTL7D_054.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 54) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_054_00 : ~halts (TM_from_str "1RB0LE_0RC1LG_1LD1RE_0LA0LF_1RC0RC_0RC0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RG_1RD1LE_0RA0RF_1LC0LC_0LC0RB_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_054_01 : ~halts (TM_from_str "1RB0LE_0RC1RA_1LD0RG_1LA1LG_1RF1LC_1LD---_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LA_1RD0LG_1RA1RG_1LF1RC_1RD---_0LE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_054_02 : ~halts (TM_from_str "1RB0LE_0RC1RC_1LD1RB_0LA1LF_1LA0LB_1LG0RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LC_1RD1LB_0RA1RF_1RA0RB_1RG0LB_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_054_03 : ~halts (TM_from_str "1RB0LE_0RC1RC_1LD1RB_0LA1LF_1LA1LD_1LG0RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LC_1RD1LB_0RA1RF_1RA1RD_1RG0LB_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_054_04 : ~halts (TM_from_str "1RB0LE_0RC1RD_0LD---_1LE1RF_1LG0RD_1RE0RA_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_0RD---_1RE1LF_1RG0LD_1LE0LA_1RF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_054_05 : ~halts (TM_from_str "1RB0LE_0RC1RD_1LA1RA_1RC0RF_0LF1LA_1RA1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LD_1RA1LA_1LC0LF_0RF1RA_1LA1RG_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_054_06 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD0RA_0LA0LD_0RC1LD_1RA0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD0LA_0RA0RD_0LC1RD_1LA0LG_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_054_07 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1LC_1LA1LG_1LC---_0RG0LG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD1RC_1RA1RG_1RC---_0LG0RG_0LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_054_08 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1LC_1LA1LG_1LC---_0RG0RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD1RC_1RA1RG_1RC---_0LG0LG_0LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_054_09 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1LC_1LA1LG_1LC---_1LB0RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD1RC_1RA1RG_1RC---_1RB0LG_0LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_054_10 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1LC_1LA1LG_1LC---_1LG0RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1RD1RC_1RA1RG_1RC---_1RG0LG_0LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_054_11 : ~halts (TM_from_str "1RB0LE_0RC1RG_1LD0RE_1LA---_0LF0LA_0RA0LD_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1RD0LE_1RA---_0RF0RA_0LA0RD_0RG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_054_12 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD1RB_1RE1RF_1LA1LF_0LA0LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD1LB_1LE1LF_1RA1RF_0RA0RC_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_054_13 : ~halts (TM_from_str "1RB0LE_1LB0RC_0RG1RD_1LA0RC_1LF---_0LA0LE_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB0LC_0LG1LD_1RA0LC_1RF---_0RA0RE_1RB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_054_14 : ~halts (TM_from_str "1RB0LE_1LB1RC_0RG1LD_---1LA_1LF1LA_0RB1LC_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_0LG1RD_---1RA_1RF1RA_0LB1RC_1LF1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_054_15 : ~halts (TM_from_str "1RB0LE_1LB1RC_1LG1RD_1RE0RA_1LF0RC_1LD1LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RB1LC_1RG1LD_1LE0LA_1RF0LC_1RD1RA_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_054_16 : ~halts (TM_from_str "1RB0LE_1LC---_1LC1RD_1RF1LE_1LD0LD_0RC1RG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RC1LD_1LF1RE_1RD0RD_0LC1LG_0LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_054_17 : ~halts (TM_from_str "1RB0LE_1LC0LA_1LE1LD_1LA---_1RF0LC_0RG0RA_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RA_1RE1RD_1RA---_1LF0RC_0LG0LA_1RD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_054_18 : ~halts (TM_from_str "1RB0LE_1LC0LC_0LD1LB_0RE1RA_1RF0RG_1RA0RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RC_0RD1RB_0LE1LA_1LF0LG_1LA0LD_0LB---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_054_19 : ~halts (TM_from_str "1RB0LE_1LC0LD_1RA1RD_0LE1LB_0LC1RF_0RE1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RD_1LA1LD_0RE1RB_0RC1LF_0LE1LG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_054_20 : ~halts (TM_from_str "1RB0LE_1LC0LD_1RA1RD_0LE1LB_0LC1RF_0RE1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RD_1LA1LD_0RE1RB_0RC1LF_0LE1LG_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_054_21 : ~halts (TM_from_str "1RB0LE_1LC0LF_---0RD_0RF1RE_1LA0RD_1LG1RF_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RF_---0LD_0LF1LE_1RA0LD_1RG1LF_1RB0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_054_22 : ~halts (TM_from_str "1RB0LE_1LC0LF_1RF0LD_1RE1LB_0LD1LG_1RA0RC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RF_1LF0RD_1LE1RB_0RD1RG_1LA0LC_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_054_23 : ~halts (TM_from_str "1RB0LE_1LC0LF_1RF1LD_0RA0RC_1LB1LG_1RA0RC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RF_1LF1RD_0LA0LC_1RB1RG_1LA0LC_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_054_24 : ~halts (TM_from_str "1RB0LE_1LC0LF_1RF1LD_1RC0RA_1LB1LG_1RA0RC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RF_1LF1RD_1LC0LA_1RB1RG_1LA0LC_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
