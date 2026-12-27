(* CTL7D_5981.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5981) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5981_00 : ~halts (TM_from_str "1RB0RC_1LC1RF_---0LD_1LE1RB_0RB1LA_1RG1RE_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_---0RD_1RE1LB_0LB1RA_1LG1LE_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5981_01 : ~halts (TM_from_str "1RB0RC_1RC0RE_0RD1RD_0LE1RC_1LF0RG_1LA0LF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LE_0LD1LD_0RE1LC_1RF0LG_1RA0RF_1RE---") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5981_02 : ~halts (TM_from_str "1RB0RC_1RC0RE_1LA1LD_0LD1RA_1LE0RF_---0RG_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0LE_1RA1RD_0RD1LA_1RE0LF_---0LG_1RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5981_03 : ~halts (TM_from_str "1RB0RC_1RC1LE_0RD---_1LE0LG_0RF1LB_1LG1RF_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RE_0LD---_1RE0RG_0LF1RB_1RG1LF_0RA1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5981_04 : ~halts (TM_from_str "1RB0RC_1RC1RA_1LD0LG_0RB0LE_1LD0LF_0LE0RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LA_1RD0RG_0LB0RE_1RD0RF_0RE0LF_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5981_05 : ~halts (TM_from_str "1RB0RD_0RC0LF_1LD1RE_0RC1LG_1LB1RC_0LA1LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RF_1RD1LE_0LC1RG_1RB1LC_0RA1RD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5981_06 : ~halts (TM_from_str "1RB0RD_0RC0LG_0RD1RC_1LE0RF_0LB0LF_1LF0LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RG_0LD1LC_1RE0LF_0RB0RF_1RF0RA_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5981_07 : ~halts (TM_from_str "1RB0RD_0RC1LD_1LB1RC_0RA1LE_1RC0LF_0LG1LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RD_1RB1LC_0LA1RE_1LC0RF_0RG1RD_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5981_08 : ~halts (TM_from_str "1RB0RD_0RC1RG_1LD0LE_0LE0RC_0RA1LF_0LG---_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LG_1RD0RE_0RE0LC_0LA1RF_0RG---_1RA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5981_09 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_1LE0RF_1RF---_0RB0RG_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_1RE0LF_1LF---_0LB0LG_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5981_10 : ~halts (TM_from_str "1RB0RD_1LC---_0LE1RA_0RB0RF_0LC0RG_0LB1LE_0RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RE1LA_0LB0LF_0RC0LG_0RB1RE_0LG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5981_11 : ~halts (TM_from_str "1RB0RD_1LC0LC_0RA1LB_0RE1RD_1LF1RG_1LC---_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RC_0LA1RB_0LE1LD_1RF1LG_1RC---_1LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5981_12 : ~halts (TM_from_str "1RB0RD_1LC0RA_0LG0LD_0LE0LB_0RF1LD_0RB---_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_0RG0RD_0RE0RB_0LF1RD_0LB---_1RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5981_13 : ~halts (TM_from_str "1RB0RD_1LC0RA_0RC0LD_1LE0LB_1LA0LF_1LA0RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_0LC0RD_1RE0RB_1RA0RF_1RA0LG_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5981_14 : ~halts (TM_from_str "1RB0RD_1LC0RF_0LC1RA_1RE0RA_0LB1LG_0RG---_1LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_0RC1LA_1LE0LA_0RB1RG_0LG---_1RE1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5981_15 : ~halts (TM_from_str "1RB0RD_1LC0RG_0RA1LB_---1RE_0LF1RF_1RB1RA_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_0LA1RB_---1LE_0RF1LF_1LB1LA_0RC1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5981_16 : ~halts (TM_from_str "1RB0RD_1LC0RG_1LD0LC_0RE0LB_1RF0LD_0RA1RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LG_1RD0RC_0LE0RB_1LF0RD_0LA1LE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5981_17 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RD0LB_0RF1LE_---0RA_1LG0RG_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_1LD0RB_0LF1RE_---0LA_1RG0LG_0RC1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5981_18 : ~halts (TM_from_str "1RB0RD_1LC1RA_0LE0LD_1LC1LE_0LF0LC_1RF1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_0RE0RD_1RC1RE_0RF0RC_1LF1LG_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5981_19 : ~halts (TM_from_str "1RB0RD_1LC1RA_1LE0RD_0LG0RB_1LF---_0RC1LD_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LA_1RE0LD_0RG0LB_1RF---_0LC1RD_0RC1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5981_20 : ~halts (TM_from_str "1RB0RD_1LC1RB_1LF1LA_0LA1RE_---1RC_0RG0LF_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LB_1RF1RA_0RA1LE_---1LC_0LG0RF_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5981_21 : ~halts (TM_from_str "1RB0RD_1LC1RD_0LG1LA_1LF1RE_1RD0RE_1LC1LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LD_0RG1RA_1RF1LE_1LD0LE_1RC1RD_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5981_22 : ~halts (TM_from_str "1RB0RD_1RC1RD_0RD1LC_1LE1RA_1RB1LF_0LG0LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LD_0LD1RC_1RE1LA_1LB1RF_0RG0RE_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5981_23 : ~halts (TM_from_str "1RB0RE_0LC0RG_0RA0LD_1LC1LE_0RF---_1LB1RE_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LG_0LA0RD_1RC1RE_0LF---_1RB1LE_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5981_24 : ~halts (TM_from_str "1RB0RE_0LC0RG_0RA1LD_1LC1RE_---0RF_1LB1RE_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LG_0LA1RD_1RC1LE_---0LF_1RB1LE_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
