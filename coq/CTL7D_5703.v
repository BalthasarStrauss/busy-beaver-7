(* CTL7D_5703.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5703) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5703_00 : ~halts (TM_from_str "1RB0RG_0LC1LE_---1LD_1LA0LD_1RB0RF_1LC1RG_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RE_---1RD_1RA0RD_1LB0LF_1RC1LG_1LE1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5703_01 : ~halts (TM_from_str "1RB0RG_0LC1RD_1LA1LC_---1RE_0RF0LG_1LB0RC_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LD_1RA1RC_---1LE_0LF0RG_1RB0LC_0LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5703_02 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RD0LB_0RA1RC_0RF0LF_0RC1LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_1LD0RB_0LA1LC_0LF0RF_0LC1RB_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5703_03 : ~halts (TM_from_str "1RB0RG_1LC0LF_0LD0LC_0RE0LA_0RA---_1LG1LE_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_0RD0RC_0LE0RA_0LA---_1RG1RE_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5703_04 : ~halts (TM_from_str "1RB0RG_1LC0RA_1RB0LD_0LE0LG_0RF1LD_0RB---_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LA_1LB0RD_0RE0RG_0LF1RD_0LB---_1RC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5703_05 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LA0LD_0LC0LF_1RA0LC_1LE---_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1RA0RD_0RC0RF_1LA0RC_1RE---_1RC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5703_06 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LF1LD_1LE0RF_0RD---_1LG0LC_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RF1RD_1RE0LF_0LD---_1RG0RC_1RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5703_07 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LG0LD_1LE1LF_0RD---_1LC0LC_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RG0RD_1RE1RF_0LD---_1RC0RC_1RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5703_08 : ~halts (TM_from_str "1RB0RG_1LC1RC_1LA0LD_1LE1RC_1LF---_0LC0LE_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_1RA0RD_1RE1LC_1RF---_0RC0RE_1LA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5703_09 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE0LD_0LB0RC_0RA0RF_0LC1RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LE0RD_0RB0LC_0LA0LF_0RC1LD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5703_10 : ~halts (TM_from_str "1RB0RG_1RC---_1RD1RA_0LE0RG_1LF0RD_0RA0LG_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1LD1LA_0RE0LG_1RF0LD_0LA0RG_1RE0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5703_11 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD0RB_1LF1LE_0RA0LC_1RE0LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1RD0LB_1RF1RE_0LA0RC_1LE0RC_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5703_12 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD1LB_1LF1LE_1LC0LE_1RC---_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD1RB_1RF1RE_1RC0RE_1LC---_0LE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5703_13 : ~halts (TM_from_str "1RB0RG_1RC1RB_0RD0RF_1LE---_0LE1LB_1LF0RA_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LB_0LD0LF_1RE---_0RE1RB_1RF0LA_1LE0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5703_14 : ~halts (TM_from_str "1RB1LA_0RC0RD_1LC0LA_0RB0LE_1LF1RD_1LE0LG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LD_1RC0RA_0LB0RE_1RF1LD_1RE0RG_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5703_15 : ~halts (TM_from_str "1RB1LA_0RC1LD_1LC0LA_1LD1RE_---0RF_0RG0LD_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RD_1RC0RA_1RD1LE_---0LF_0LG0RD_0LC0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5703_16 : ~halts (TM_from_str "1RB1LA_1RC0LE_1RD1RF_1LA1RG_0RC1LE_0RD1RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RE_1LD1LF_1RA1LG_0LC1RE_0LD1LB_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5703_17 : ~halts (TM_from_str "1RB1LA_1RC0LG_1RD0LA_1LE0RC_---1LF_0LB0LC_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RG_1LD0RA_1RE0LC_---1RF_0RB0RC_1RD0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5703_18 : ~halts (TM_from_str "1RB1LB_1LC0LG_1LD0LD_0RE0LC_0RF0RA_---1LG_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RG_1RD0RD_0LE0RC_0LF0LA_---1RG_1LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5703_19 : ~halts (TM_from_str "1RB1LB_1LC0RC_---0LD_1LE0RD_1LF1LB_0RG0LC_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LC_---0RD_1RE0LD_1RF1RB_0LG0RC_0LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5703_20 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD1RB_1LE0LD_1LA0LF_1LG0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_1RD1LB_1RE0RD_1RA0RF_1RG0RE_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5703_21 : ~halts (TM_from_str "1RB1LB_1RC1RG_0RD0RC_1LE0RF_0LE0RB_0RG---_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LG_0LD0LC_1RE0LF_0RE0LB_0LG---_1RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5703_22 : ~halts (TM_from_str "1RB1LC_0LC0RC_0RA0RD_1LE1RD_1LF1LG_1RA---_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LC_0LA0LD_1RE1LD_1RF1RG_1LA---_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5703_23 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LB1LD_0RG1RE_0RF---_0LA1RB_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RD_1RB1RD_0LG1LE_0LF---_0RA1LB_1RF0LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5703_24 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RB1LF_1RB0LE_1RD---_1LG0LA_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_0LB1RF_1LB0RE_1LD---_1RG0RA_0RE0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
