(* CTL7D_378.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 378) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_378_00 : ~halts (TM_from_str "1RB0LD_1LC1LB_1RE1RD_1LB1LA_---1RF_1LD0RG_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RB_1LE1LD_1RB1RA_---1LF_1RD0LG_1LC0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_378_01 : ~halts (TM_from_str "1RB0LD_1LC1LD_1RE0LD_1RA1LB_0RG1RF_1LA1RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RD_1LE0RD_1LA1RB_0LG1LF_1RA1LE_---1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_378_02 : ~halts (TM_from_str "1RB0LD_1LC1LE_0RD0LB_1LA0LD_---1RF_1RG0RF_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RE_0LD0RB_1RA0RD_---1LF_1LG0LF_0LA1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_378_03 : ~halts (TM_from_str "1RB0LD_1LC1RB_---1LD_1LE1LG_0LF0LE_1RF0RA_0LC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_---1RD_1RE1RG_0RF0RE_1LF0LA_0RC0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_378_04 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RF1RD_1LG0LE_---0RB_1RG1RC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_0LF1LD_1RG0RE_---0LB_1LG1LC_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_378_05 : ~halts (TM_from_str "1RB0LD_1LC1RF_0RE1LD_0LC0RA_1LA0LD_1RG1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LF_0LE1RD_0RC0LA_1RA0RD_1LG1LE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_378_06 : ~halts (TM_from_str "1RB0LD_1LC1RF_0RG1LD_1RC0LE_1LF1RG_0RA0LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LF_0LG1RD_1LC0RE_1RF1LG_0LA0RC_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_378_07 : ~halts (TM_from_str "1RB0LD_1LC1RG_0RF1RA_0LE1LE_1LC1LD_---1RC_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LG_0LF1LA_0RE1RE_1RC1RD_---1LC_0RC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_378_08 : ~halts (TM_from_str "1RB0LD_1RC---_1LA0LE_0LF0LE_0LB0LE_1RF0RG_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RA0RE_0RF0RE_0RB0RE_1LF0LG_0LE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_378_09 : ~halts (TM_from_str "1RB0LD_1RC---_1LC0LD_0LF0LE_0LB0LE_1RF0RG_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RC0RD_0RF0RE_0RB0RE_1LF0LG_0LE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_378_10 : ~halts (TM_from_str "1RB0LD_1RC---_1LD0RE_1RA0LA_1RF1RF_1RG0LG_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RD0LE_1LA0RA_1LF1LF_1LG0RG_1RE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_378_11 : ~halts (TM_from_str "1RB0LD_1RC---_1LD1RF_0LE0LA_0RF0LG_0RC1RB_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RD1LF_0RE0RA_0LF0RG_0LC1LB_1LC1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_378_12 : ~halts (TM_from_str "1RB0LD_1RC---_1RD1RG_0LE1RC_1RA1LF_1LE0LA_1LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1LD1LG_0RE1LC_1LA1RF_1RE0RA_1RE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_378_13 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LD0RA_1LE1LE_1RF1LA_0RB0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_1RD0LA_1RE1RE_1LF1RA_0LB0LG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_378_14 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LD0RF_0RE0LA_0LF---_1RG1RD_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_1RD0LF_0LE0RA_0RF---_1LG1LD_1LB1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_378_15 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LD1RC_0LG1LE_1RF1LA_1RA0RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_1RD1LC_0RG1RE_1LF1RA_1LA0LC_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_378_16 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LD0RE_1RA0LA_0RF1RG_0LD0RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_1RD0LE_1LA0RA_0LF1LG_0RD0LC_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_378_17 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LD0RE_1RA0LA_0RF1RG_1LG0LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_1RD0LE_1LA0RA_0LF1LG_1RG0RG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_378_18 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LD1LC_1LF1LE_1LB1RA_1RG1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_1RD1RC_1RF1RE_1RB1LA_1LG1LF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_378_19 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LD1RG_1LA0LA_1RA1RF_1LC---_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_1RD1LG_1RA0RA_1LA1LF_1RC---_0LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_378_20 : ~halts (TM_from_str "1RB0LD_1RC0LF_0LD0RA_1LF0LE_---0RD_1LA0LG_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_0RD0LA_1RF0RE_---0LD_1RA0RG_1LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_378_21 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD0RE_1LE0RF_1LA0LG_0RG---_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_0LD0LE_1RE0LF_1RA0RG_0LG---_1RA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_378_22 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA---_1RF1LE_1LD1LG_1RA0LE_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA---_1LF1RE_1RD1RG_1LA0RE_1LB1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_378_23 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0LF_0RE1LE_0LC1LG_1LE0LB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0RF_0LE1RE_0RC1RG_1RE0RB_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_378_24 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RA_1RB1LE_0RF0LF_0LA0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LA_1LB1RE_0LF0RF_0RA0RG_1RD---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
