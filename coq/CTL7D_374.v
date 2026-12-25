(* CTL7D_374.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 374) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_374_00 : ~halts (TM_from_str "1RB0LC_1RC1LD_1LD---_0LG1RE_1LB0RF_1RE0RA_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RD_1RD---_0RG1LE_1RB0LF_1LE0LA_0RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_374_01 : ~halts (TM_from_str "1RB0LC_1RC1LG_1RD1LA_0RE0LG_0RF1RC_1LG---_1LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RG_1LD1RA_0LE0RG_0LF1LC_1RG---_1RC1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_374_02 : ~halts (TM_from_str "1RB0LC_1RC1RA_1LD1RF_0RG0LE_1LB1LE_0LG0RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LA_1RD1LF_0LG0RE_1RB1RE_0RG0LD_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_374_03 : ~halts (TM_from_str "1RB0LC_1RC1RA_1RD0RF_0LE0RG_0LF1LE_0RA1LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LA_1LD0LF_0RE0LG_0RF1RE_0LA1RF_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_374_04 : ~halts (TM_from_str "1RB0LC_1RC1RD_0LD1LF_1RE1LA_0RA0LB_0LG0LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LD_0RD1RF_1LE1RA_0LA0RB_0RG0RD_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_374_05 : ~halts (TM_from_str "1RB0LC_1RC1RE_0LA1LD_1RB1LC_1RF0RG_0RC---_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_0RA1RD_1LB1RC_1LF0LG_0LC---_1RC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_374_06 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA1LD_1LC0LF_1RA0LD_0LG0RE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RA1RD_1RC0RF_1LA0RD_0RG0LE_---0LE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_374_07 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LC0LD_1RG1LE_0RF1LF_1RA1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LG_1RC0RD_1LG1RE_0LF1RF_1LA1LA_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_374_08 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD0RF_1RE0LA_0LF1RC_1RE1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD0LF_1LE0RA_0RF1LC_1LE1LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_374_09 : ~halts (TM_from_str "1RB0LD_0LB0RC_1LD1RF_1RE0LA_1RB1RC_0LF0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RB0LC_1RD1LF_1LE0RA_1LB1LC_0RF0LG_1LE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_374_10 : ~halts (TM_from_str "1RB0LD_0LB0RC_1RD1LA_1LE0RA_1LF1LD_1LA0LG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RB0LC_1LD1RA_1RE0LA_1RF1RD_1RA0RG_1LF---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_374_11 : ~halts (TM_from_str "1RB0LD_0LB0RC_1RD1LA_1LE0RA_1LF1LD_1LA1LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RB0LC_1LD1RA_1RE0LA_1RF1RD_1RA1RG_1LC---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_374_12 : ~halts (TM_from_str "1RB0LD_0LB1RC_1LD1RE_1RB1LA_0RF0RD_1RG0RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RB1LC_1RD1LE_1LB1RA_0LF0LD_1LG0LB_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_374_13 : ~halts (TM_from_str "1RB0LD_0LC---_0LD1LC_1RE0LE_1RF1LA_1LC0LG_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC---_0RD1RC_1LE0RE_1LF1RA_1RC0RG_0LC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_374_14 : ~halts (TM_from_str "1RB0LD_0LC---_1LE1LD_0LC1LC_0RF0LA_1RB1RG_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC---_1RE1RD_0RC1RC_0LF0RA_1LB1LG_0LE1LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_374_15 : ~halts (TM_from_str "1RB0LD_0LC0LB_1LD1RC_0LF1LE_1LA1LA_1RG0RC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0RB_1RD1LC_0RF1RE_1RA1RA_1LG0LC_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_374_16 : ~halts (TM_from_str "1RB0LD_0LC1RB_1RF1RD_0RE---_1LF0RB_1LG0LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LB_1LF1LD_0LE---_1RF0LB_1RG0RG_0RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_374_17 : ~halts (TM_from_str "1RB0LD_0LC1RD_1LD1RC_1RG1LE_0LF1LA_0LB0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LD_1RD1LC_1LG1RE_0RF1RA_0RB0RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_374_18 : ~halts (TM_from_str "1RB0LD_0LC1RE_1RD1RC_0LE1LD_1RF0LD_0RG---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LE_1LD1LC_0RE1RD_1LF0RD_0LG---_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_374_19 : ~halts (TM_from_str "1RB0LD_0LC1RG_0LD1RD_0LE1LD_1RF1LE_0RB1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LG_0RD1LD_0RE1RD_1LF1RE_0LB1LF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_374_20 : ~halts (TM_from_str "1RB0LD_0LC1RG_1LG1RD_0LE1LD_1RF1LE_0RB1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LG_1RG1LD_0RE1RD_1LF1RE_0LB1LF_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_374_21 : ~halts (TM_from_str "1RB0LD_0RC---_0RD0RG_1LE0LE_1LF1LE_1RC1RA_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC---_0LD0LG_1RE0RE_1RF1RE_1LC1LA_1LF0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_374_22 : ~halts (TM_from_str "1RB0LD_0RC0LB_1LD1RC_1RE1LF_1RG0LA_1LA0RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RB_1RD1LC_1LE1RF_1LG0RA_1RA0LD_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_374_23 : ~halts (TM_from_str "1RB0LD_0RC0LB_1RD0RE_1LB1LD_1RF0LE_0RG---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RB_1LD0LE_1RB1RD_1LF0RE_0LG---_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_374_24 : ~halts (TM_from_str "1RB0LD_0RC0LD_1RD0RB_1LE0LE_0RF0RD_1LF1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RD_1LD0LB_1RE0RE_0LF0LD_1RF1RG_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
