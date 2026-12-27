(* CTL7D_4609.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4609) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4609_00 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0LE_1LE1RG_1LF1LF_1LE0LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0RE_1RE1LG_1RF1RF_1RE0RA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4609_01 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1RE_0RB0LD_1LA1LE_1RB1RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD1LE_0LB0RD_1RA1RE_1LB1LG_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4609_02 : ~halts (TM_from_str "1RB1RB_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LA0LG_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4609_03 : ~halts (TM_from_str "1RB1RC_0LC1LB_0RE1LD_1RB1LE_1RF0LB_0RG0RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1RB_0LE1RD_1LB1RE_1LF0RB_0LG0LA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4609_04 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0LF_0RE0RD_1LF1RE_1RF0LG_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0RF_0LE0LD_1RF1LE_1LF0RG_1LA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4609_05 : ~halts (TM_from_str "1RB1RC_1LC0RA_1RA1LD_1LE0LF_0RD---_1LG1LF_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LA_1LA1RD_1RE0RF_0LD---_1RG1RF_0LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4609_06 : ~halts (TM_from_str "1RB1RC_1LC0RB_1LD1RA_0RC1LE_1LF0LD_0LD0LG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LB_1RD1LA_0LC1RE_1RF0RD_0RD0RG_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4609_07 : ~halts (TM_from_str "1RB1RC_1LC1LB_1LD1RA_1RG0LE_0RF0LE_1RA0RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1RB_1RD1LA_1LG0RE_0LF0RE_1LA0LG_---1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4609_08 : ~halts (TM_from_str "1RB1RD_0LC1LB_1RD0LB_0RE1RC_1LE1LF_0RA0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC1RB_1LD0RB_0LE1LC_1RE1RF_0LA0RG_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4609_09 : ~halts (TM_from_str "1RB1RD_1LB1LC_1RA0RF_---1RE_0RF0LG_0RB0RE_1LG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RB1RC_1LA0LF_---1LE_0LF0RG_0LB0LE_1RG1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4609_10 : ~halts (TM_from_str "1RB1RD_1LC0LA_0RA1LB_1RF1RE_---1RA_0RG0LB_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RA_0LA1RB_1LF1LE_---1LA_0LG0RB_1RB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4609_11 : ~halts (TM_from_str "1RB1RD_1LC0LE_0RA0LB_1RA1RF_1LB1LB_0RC1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_0LA0RB_1LA1LF_1RB1RB_0LC1LG_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4609_12 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RD0LC_1LA0RB_0RG1LF_0LB0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1LD0RC_1RA0LB_0LG1RF_0RB0RF_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4609_13 : ~halts (TM_from_str "1RB1RE_1LC1RB_0RA1LD_1LC0LC_1RC0RF_1RG0LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_0LA1RD_1RC0RC_1LC0LF_1LG0RE_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4609_14 : ~halts (TM_from_str "1RB1RE_1RC1LD_0RD1RA_1LA0LE_1RF0LD_0RC0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_0LD1LA_1RA0RE_1LF0RD_0LC0LG_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4609_15 : ~halts (TM_from_str "1RB1RE_1RC1LD_0RD1RA_1LA0LE_1RF0LD_0RC0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_0LD1LA_1RA0RE_1LF0RD_0LC0LG_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4609_16 : ~halts (TM_from_str "1RB1RE_1RC1LD_0RD1RA_1LA0LE_1RF0LD_0RC1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1RD_0LD1LA_1RA0RE_1LF0RD_0LC1LG_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4609_17 : ~halts (TM_from_str "1RB1RF_0RC1LD_1LB1RC_1LE0LB_1RA0RD_1RG0LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RD_1RB1LC_1RE0RB_1LA0LD_1LG0RE_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4609_18 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LE0LD_0LC0RD_0RF1LC_1RA0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0RE0RD_0RC0LD_0LF1RC_1LA0LG_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4609_19 : ~halts (TM_from_str "1RB1RF_1LC0RB_1RG1LD_1LE0RG_1RF0LB_---1RA_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LB_1LG1RD_1RE0LG_1LF0RB_---1LA_1RB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4609_20 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_0RG---_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_0LG---_1LA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4609_21 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_0RG---_1RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_0LG---_1LE1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4609_22 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RD0LC_1LE0RB_0LB0LE_1LG---_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LD0RC_1RE0LB_0RB0RE_1RG---_1RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4609_23 : ~halts (TM_from_str "1RB1RF_1LC1RB_1LE1LD_0RB0LC_1RA0LA_0RG---_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LB_1RE1RD_0LB0RC_1LA0RA_0LG---_0RC1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4609_24 : ~halts (TM_from_str "1RB1RF_1LC1RD_1LB1LD_1RE0RG_---1RA_0RG0LB_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LD_1RB1RD_1LE0LG_---1LA_0LG0RB_1LA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
