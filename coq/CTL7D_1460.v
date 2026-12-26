(* CTL7D_1460.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1460) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1460_00 : ~halts (TM_from_str "1RB0RG_1LC0RF_0RA0LD_1LE---_0LC0LB_0RC1RD_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_0LA0RD_1RE---_0RC0RB_0LC1LD_1RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1460_01 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD1LB_0RE1LB_1RF0LD_1RA1RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1RD1RB_0LE1RB_1LF0RD_1LA1LE_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1460_02 : ~halts (TM_from_str "1RB0RG_1LC1LF_1RE0LD_0LB1RF_---1RA_1LB0RD_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RF_1LE0RD_0RB1LF_---1LA_1RB0LD_0LC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1460_03 : ~halts (TM_from_str "1RB0RG_1LC1LF_1RE1LD_0LE1LC_0RA0LC_1RE1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RF_1LE1RD_0RE1RC_0LA0RC_1LE1LF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1460_04 : ~halts (TM_from_str "1RB0RG_1LC1LG_0RE0LD_1LB1RF_---1RD_0RA1LC_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RG_0LE0RD_1RB1LF_---1LD_0LA1RC_1RD1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1460_05 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LE0LD_0LB1LC_0RF0RE_---0LG_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RE0RD_0RB1RC_0LF0LE_---0RG_1LD0LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1460_06 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RD0LC_1LE0RB_0LF0LE_1LC1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1LD0RC_1RE0LB_0RF0RE_1RC1LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1460_07 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RE0LD_0RE0LC_1LF0RB_0LB0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1LE0RD_0LE0RC_1RF0LB_0RB0RF_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1460_08 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LA0LD_1LE---_0LF1LF_0LC0RA_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1RA0RD_1RE---_0RF1RF_0RC0LA_1LB1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1460_09 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD0LD_1RA0LC_0RF0LF_0LD1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD0RD_1LA0RC_0LF0RF_0RD1LA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1460_10 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LD1LD_1LE0LB_0RB0LC_0RA0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_0RD1RD_1RE0RB_0LB0RC_0LA0RD_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1460_11 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD0LD_1LE0LC_1RB0RD_0RA0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD0RD_1RE0RC_1LB0LD_0LA0LE_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1460_12 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD1LB_1LE0LC_1RC---_0RA0RB_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD1RB_1RE0RC_1LC---_0LA0LB_0LD1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1460_13 : ~halts (TM_from_str "1RB0RG_1LC1RG_1LD0LC_0LE0LG_1RE0RF_1RA---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LG_1RD0RC_0RE0RG_1LE0LF_1LA---_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1460_14 : ~halts (TM_from_str "1RB0RG_1RC0LC_1LD1RE_0LA1LE_0RA1RF_---1LA_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RC_1RD1LE_0RA1RE_0LA1LF_---1RA_0RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1460_15 : ~halts (TM_from_str "1RB0RG_1RC0LC_1RD1RC_1LE0RA_1RG0LF_1LC0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RC_1LD1LC_1RE0LA_1LG0RF_1RC0RE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1460_16 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD1LF_0LE1RA_1LF1LE_1RG0LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1LD1RF_0RE1LA_1RF1RE_1LG0RC_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1460_17 : ~halts (TM_from_str "1RB0RG_1RC0RD_0LD0RC_0LE1LD_1RF0RC_1RA1LF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_0RD0LC_0RE1RD_1LF0LC_1LA1RF_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1460_18 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LD0RE_0LB0LE_0RA0LF_0LD1LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_1RD0LE_0RB0RE_0LA0RF_0RD1RA_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1460_19 : ~halts (TM_from_str "1RB0RG_1RC0RF_1LD0RF_0LE0LD_1LF1LD_1RA0LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LF_1RD0LF_0RE0RD_1RF1RD_1LA0RF_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1460_20 : ~halts (TM_from_str "1RB0RG_1RC1LB_0LB0RD_0RF0RE_1RA0LF_1LF0LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RB_0RB0LD_0LF0LE_1LA0RF_1RF0RB_---1RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1460_21 : ~halts (TM_from_str "1RB0RG_1RC1LC_0RD0RF_1LE0LD_1LB0RB_1RA0RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RC_0LD0LF_1RE0RD_1RB0LB_1LA0LB_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1460_22 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0RA_---1LE_1RC0RB_1RB0LB_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_1RD0LA_---1RE_1LC0LB_1LB0RB_1LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1460_23 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD1RA_---1LE_1LF0LE_1LB1LF_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD1LA_---1RE_1RF0RE_1RB1RF_1LA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1460_24 : ~halts (TM_from_str "1RB0RG_1RC1RG_0RD0RA_1RE---_1LF0LA_0LA1LE_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LG_0LD0LA_1LE---_1RF0RA_0RA1RE_0RE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
