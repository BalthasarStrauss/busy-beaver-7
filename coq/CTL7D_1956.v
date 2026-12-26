(* CTL7D_1956.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1956) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1956_00 : ~halts (TM_from_str "1RB1RC_1LA0RD_0RG0RD_1LE1RA_1LF1LA_1RD0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0LD_0LG0LD_1RE1LA_1RF1RA_1LD0RE_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1956_01 : ~halts (TM_from_str "1RB1RC_1LA1RF_0RE1LD_0LE0LC_1RA0LC_1RG---_1RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0LE1RD_0RE0RC_1LA0RC_1LG---_1LD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1956_02 : ~halts (TM_from_str "1RB1RC_1LC0LE_0RD1LB_1RF1RC_1LA0LB_1RA0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RE_0LD1RB_1LF1LC_1RA0RB_1LA0LG_---1LE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1956_03 : ~halts (TM_from_str "1RB1RC_1LC0RF_0LD1LB_0LE0RB_1RF0LC_1RG1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_0RD1RB_0RE0LB_1LF0RC_1LG1LB_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1956_04 : ~halts (TM_from_str "1RB1RC_1LC0RF_1LF0LD_1RE0LE_0RB1LG_0LD1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0LF_1RF0RD_1LE0RE_0LB1RG_0RD1RF_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1956_05 : ~halts (TM_from_str "1RB1RC_1LC1RB_1RG1LD_0LE0RG_0LF1LD_1LC0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LB_1LG1RD_0RE0LG_0RF1RD_1RC0LA_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1956_06 : ~halts (TM_from_str "1RB1RC_1LC1RE_---1LD_1LA0LD_1RF0LB_1RG1RF_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LE_---1RD_1RA0RD_1LF0RB_1LG1LF_0LA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1956_07 : ~halts (TM_from_str "1RB1RC_1LC1RF_1LD0LB_1LE1LC_1RC---_0LF0RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1RD0RB_1RE1RC_1LC---_0RF0LG_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1956_08 : ~halts (TM_from_str "1RB1RC_1LC1RF_1LD0LD_0LE0LC_1RE0RB_1RG---_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LF_1RD0RD_0RE0RC_1LE0LB_1LG---_1RC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1956_09 : ~halts (TM_from_str "1RB1RC_1LC1RG_1LE0LD_1LC0RG_1LF1LC_1LG---_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC1LG_1RE0RD_1RC0LG_1RF1RC_1RG---_1LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1956_10 : ~halts (TM_from_str "1RB1RC_1RC---_1LD0RA_1LE1LD_0LF0LE_0RG0LD_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1RD0LA_1RE1RD_0RF0RE_0LG0RD_1LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1956_11 : ~halts (TM_from_str "1RB1RC_1RC---_1RD0LC_1RE0LD_0RF0RA_1LG0RG_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC---_1LD0RC_1LE0RD_0LF0LA_1RG0LG_1RC0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1956_12 : ~halts (TM_from_str "1RB1RC_1RC0LF_1RD0RB_0RE1RF_1LF---_1LB0LG_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0RF_1LD0LB_0LE1LF_1RF---_1RB0RG_0LE1RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1956_13 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LD0RF_1RA0LE_0RC0LD_1RA1RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_1RD0LF_1LA0RE_0LC0RD_1LA1LA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1956_14 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LD0RF_1RA0LE_1RB0LD_1RA1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_1RD0LF_1LA0RE_1LB0RD_1LA1LA_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1956_15 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LD0RF_1RA0LE_1RG0LD_1RA1RA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1LC0LG_1RD0LF_1LA0RE_1LG0RD_1LA1LA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1956_16 : ~halts (TM_from_str "1RB1RD_0LB1RC_1RD---_1LE0RG_1RF0LF_1RB0LE_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RB1LC_1LD---_1RE0LG_1LF0RF_1LB0RE_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1956_17 : ~halts (TM_from_str "1RB1RD_0LC0RC_1RA1LA_---0LE_1RF1LE_0LC1LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_0RC0LC_1LA1RA_---0RE_1LF1RE_0RC1RG_0RF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1956_18 : ~halts (TM_from_str "1RB1RD_1LC---_1LE1RA_0RE0RG_0LF0LE_1LG1LE_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC---_1RE1LA_0LE0LG_0RF0RE_1RG1RE_1LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1956_19 : ~halts (TM_from_str "1RB1RD_1LC0LE_0LF1RA_1LE1RC_---0RF_1LG0RB_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0RE_0RF1LA_1RE1LC_---0LF_1RG0LB_0LC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1956_20 : ~halts (TM_from_str "1RB1RD_1LC0RA_0LG0RD_1RA1LE_0LF0LB_0RC1RB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_0RG0LD_1LA1RE_0RF0RB_0LC1LB_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1956_21 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LD0LB_1RE1LG_0RA1RE_0LC---_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_0RD0RB_1LE1RG_0LA1LE_0RC---_1LE0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1956_22 : ~halts (TM_from_str "1RB1RD_1LC0RG_1RE0LD_1RC0LF_0RA1RA_1RD1LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LG_1LE0RD_1LC0RF_0LA1LA_1LD1RD_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1956_23 : ~halts (TM_from_str "1RB1RD_1LC1LA_1RA0LB_0LE0RF_---0RC_1LB1RG_0RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RA_1LA0RB_0RE0LF_---0LC_1RB1LG_0LE1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1956_24 : ~halts (TM_from_str "1RB1RD_1LC1LA_1RA0LB_1LE0RF_1LB0RF_0RG1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RA_1LA0RB_1RE0LF_1RB0LF_0LG1LA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
