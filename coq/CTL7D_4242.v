(* CTL7D_4242.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4242) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4242_00 : ~halts (TM_from_str "1RB0LF_0LC0RA_1LA1LD_0LE1LC_1LA1LF_1RA1LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LA_1RA1RD_0RE1RC_1RA1RF_1LA1RG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4242_01 : ~halts (TM_from_str "1RB0LF_0LC0RE_0LD1LC_1RA0RG_1LB1RD_---1RE_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LE_0RD1RC_1LA0LG_1RB1LD_---1LE_0RE0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4242_02 : ~halts (TM_from_str "1RB0LF_0LC0RE_1RB1LD_1LC0LA_1RA1RE_1LG0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LE_1LB1RD_1RC0RA_1LA1LE_1RG0LA_---0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4242_03 : ~halts (TM_from_str "1RB0LF_0LC0RG_1RA1LD_0RE1LE_0LG1LC_---1RG_0RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LG_1LA1RD_0LE1RE_0RG1RC_---1LG_0LB0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4242_04 : ~halts (TM_from_str "1RB0LF_0RC---_0RD0LA_1RE1RB_1LF0LE_0RG1LG_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_0LD0RA_1LE1LB_1RF0RE_0LG1RG_1LE1LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4242_05 : ~halts (TM_from_str "1RB0LF_0RC0LF_0LC1RD_0RE0RF_1LF1RG_1LB0LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RF_0RC1LD_0LE0LF_1RF1LG_1RB0RA_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4242_06 : ~halts (TM_from_str "1RB0LF_0RC0LF_1RD0RA_1RE1RG_1LF0RB_1LA0LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RF_1LD0LA_1LE1LG_1RF0LB_1RA0RA_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4242_07 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RD_1LE0RA_1LA0LD_1LD1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LD_1RE0LA_1RA0RD_1RD1RG_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4242_08 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RE_1LE0RE_0LF1LG_1RA0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LE_1RE0LE_0RF1RG_1LA0RA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4242_09 : ~halts (TM_from_str "1RB0LF_0RC0RE_1LD0RA_1RB1LC_1RC0LF_1LA0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LE_1RD0LA_1LB1RC_1LC0RF_1RA0RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4242_10 : ~halts (TM_from_str "1RB0LF_0RC1LB_1RD1RA_0RE1RC_1LF---_1LA0LG_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RB_1LD1LA_0LE1LC_1RF---_1RA0RG_0LA1RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4242_11 : ~halts (TM_from_str "1RB0LF_0RC1LE_1RD0RE_1LB---_0LA1LE_0RG0LG_1LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_1LD0LE_1RB---_0RA1RE_0LG0RG_1RE1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4242_12 : ~halts (TM_from_str "1RB0LF_0RC1LF_1LD0RB_1LE1LD_1LG1RA_0LA1LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RF_1RD0LB_1RE1RD_1RG1LA_0RA1RC_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4242_13 : ~halts (TM_from_str "1RB0LF_0RC1LG_1LD0RB_1RE---_1LB1LA_1RE1LC_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RG_1RD0LB_1LE---_1RB1RA_1LE1RC_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4242_14 : ~halts (TM_from_str "1RB0LF_0RC1RA_0LD0RB_0LE1LF_1LA1LA_1LG1LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_0RD0LB_0RE1RF_1RA1RA_1RG1RD_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4242_15 : ~halts (TM_from_str "1RB0LF_0RC1RG_1RD---_1LE0LF_1LA0RA_1LD0LB_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_1LD---_1RE0RF_1RA0LA_1RD0RB_1LE0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4242_16 : ~halts (TM_from_str "1RB0LF_1LC0LG_1LD0RD_1RE1LD_0RB1LA_1RE0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RG_1RD0LD_1LE1RD_0LB1RA_1LE0RE_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4242_17 : ~halts (TM_from_str "1RB0LF_1LC0RA_---0LD_1RE0RA_1LF1RG_1RD0LE_0LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_---0RD_1LE0LA_1RF1LG_1LD0RE_0RG0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4242_18 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RD1RC_0RE0LG_1RF---_1LA0RF_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1LD1LC_0LE0RG_1LF---_1RA0LF_1RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4242_19 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LD1LA_0LE---_0RE1RA_1RG1LF_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0RD1RA_0RE---_0LE1LA_1LG1RF_0LC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4242_20 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RG1LD_1LE---_1RA0LC_1LA0LF_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1LG1RD_1RE---_1LA0RC_1RA0RF_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4242_21 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LE1LD_0LC1LE_1RF1RB_1RC1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_0RE1RD_0RC1RE_1LF1LB_1LC1RG_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4242_22 : ~halts (TM_from_str "1RB0LF_1LC1RA_---1LD_1RE0RA_1LA0RB_1LG1LE_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_---1RD_1LE0LA_1RA0LB_1RG1RE_1RE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4242_23 : ~halts (TM_from_str "1RB0LF_1LC1RD_---1LA_0RE0LB_1LB1RE_0LG0LC_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_---1RA_0LE0RB_1RB1LE_0RG0RC_1LE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4242_24 : ~halts (TM_from_str "1RB0LF_1LC1RD_0LC1LA_0RA0RE_0RB1RG_1RC1LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_0RC1RA_0LA0LE_0LB1LG_1LC1RD_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
