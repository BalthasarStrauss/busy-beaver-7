(* CTL7D_6017.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6017) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6017_00 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LC0LD_1LE1LG_1LF---_1LA0RA_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RC0RD_1RE1RG_1RF---_1RA0LA_1RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6017_01 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LE0LD_0RB0LG_1LF0LC_1LA0RF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RE0RD_0LB0RG_1RF0RC_1RA0LF_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6017_02 : ~halts (TM_from_str "1RB0RF_1LC1RG_1LE0LD_0LC0LB_0RA---_1LA0RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1RE0RD_0RC0RB_0LA---_1RA0LG_0LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6017_03 : ~halts (TM_from_str "1RB0RF_1RC0LE_1LD0LC_0LE0LC_1RA1RF_0RG---_1RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_1RD0RC_0RE0RC_1LA1LF_0LG---_1LE1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6017_04 : ~halts (TM_from_str "1RB0RF_1RC0RG_0LD1RD_---0RE_1LE0LA_1LF1RB_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_0RD1LD_---0LE_1RE0RA_1RF1LB_0LB0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6017_05 : ~halts (TM_from_str "1RB0RF_1RC1RA_1LD1LC_0RF1LE_---0LA_0LG1LF_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LA_1RD1RC_0LF1RE_---0RA_0RG1RF_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6017_06 : ~halts (TM_from_str "1RB0RG_0LB1RC_1RD---_0RE0RF_1LB0RD_1LF0RA_1LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RB1LC_1LD---_0LE0LF_1RB0LD_1RF0LA_1RC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6017_07 : ~halts (TM_from_str "1RB0RG_0LC---_0LD0RB_0RE1LD_0RF1LB_1RA0LA_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_0RD0LB_0LE1RD_0LF1RB_1LA0RA_1LF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6017_08 : ~halts (TM_from_str "1RB0RG_0LC0RD_---1LA_0RE1RD_1LF0LA_1LE0RD_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LD_---1RA_0LE1LD_1RF0RA_1RE0LD_1RF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6017_09 : ~halts (TM_from_str "1RB0RG_0RC0LD_1RD0RB_1LD1LE_0LE1RF_0RA---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RD_1LD0LB_1RD1RE_0RE1LF_0LA---_0LB0LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6017_10 : ~halts (TM_from_str "1RB0RG_0RC0LE_0RD1LF_1LE1RA_1LA1LC_1RD0LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_0LD1RF_1RE1LA_1RA1RC_1LD0RB_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6017_11 : ~halts (TM_from_str "1RB0RG_0RC1LD_1LD1RC_1RE1LE_0LA0LF_1LG1LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RD_1RD1LC_1LE1RE_0RA0RF_1RG1RB_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6017_12 : ~halts (TM_from_str "1RB0RG_0RC1RA_1RD0LF_1RE0LC_1LF1LC_0RA0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_1LD0RF_1LE0RC_1RF1RC_0LA0RE_1LB---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6017_13 : ~halts (TM_from_str "1RB0RG_0RC1RD_0RD1RA_1LE0RD_1LF1LB_0LE1LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LD_0LD1LA_1RE0LD_1RF1RB_0RE1RB_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6017_14 : ~halts (TM_from_str "1RB0RG_1LC0LF_0LA1LD_0RE0LC_1RA1RF_1LC1RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_0RA1RD_0LE0RC_1LA1LF_1RC1LE_1LB---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6017_15 : ~halts (TM_from_str "1RB0RG_1LC0RD_1LE1RD_1RA0RC_0LF0LB_0LD1RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LD_1RE1LD_1LA0LC_0RF0RB_0RD1LC_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6017_16 : ~halts (TM_from_str "1RB0RG_1LC1LF_1LE1LD_1LB0LD_1RB---_0RA0RB_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RF_1RE1RD_1RB0RD_1LB---_0LA0LB_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6017_17 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LE0LD_1RA0RC_1LF---_1LG0LC_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0RE0RD_1LA0LC_1RF---_1RG0RC_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6017_18 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RE0LD_0LE0LC_1RF0RG_1RB---_0RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0LE0RD_0RE0RC_1LF0LG_1LB---_0LF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6017_19 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LF1LD_1RE0LG_1LC0RE_0LC1LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1RF1RD_1LE0RG_1RC0LE_0RC1RA_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6017_20 : ~halts (TM_from_str "1RB0RG_1RC---_1LD1RG_0RC1LE_0RD0LF_1RG0LE_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1RD1LG_0LC1RE_0LD0RF_1LG0RE_1LA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6017_21 : ~halts (TM_from_str "1RB0RG_1RC0LF_1LD0RB_0LE0LD_0RF0LA_0RG1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1RD0LB_0RE0RD_0LF0RA_0LG1LF_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6017_22 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0LE_0RF0LC_0RB1LG_---0RC_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_1RD0RE_0LF0RC_0LB1RG_---0LC_1LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6017_23 : ~halts (TM_from_str "1RB1LA_0LC0RE_0RD1LC_1RF1RE_1RD0LC_1LG0RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LE_0LD1RC_1LF1LE_1LD0RC_1RG0LG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6017_24 : ~halts (TM_from_str "1RB1LA_0RC0RD_1LC0LA_0RG0LE_1LE0LF_0RA---_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LD_1RC0RA_0LG0RE_1RE0RF_0LA---_0LC0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
