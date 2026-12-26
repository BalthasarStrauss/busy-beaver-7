(* CTL7D_2268.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2268) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2268_00 : ~halts (TM_from_str "1RB1RE_1LC1RG_0RA0LD_0LB1LE_1RF0RA_1LD0RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_0LA0RD_0RB1RE_1LF0LA_1RD0LF_1RC---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2268_01 : ~halts (TM_from_str "1RB1RE_1LC1RG_1LD1LB_1RA0LC_0LE0RF_1LF1RD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LG_1RD1RB_1LA0RC_0RE0LF_1RF1LD_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2268_02 : ~halts (TM_from_str "1RB1RE_1RC---_0RD0RB_1RE1RC_1LE0LF_1LG0LA_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_0LD0LB_1LE1LC_1RE0RF_1RG0RA_0RA0LE") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2268_03 : ~halts (TM_from_str "1RB1RE_1RC---_1LD1RG_0LE0LD_1RF1LC_1RE0RD_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1RD1LG_0RE0RD_1LF1RC_1LE0LD_0LA0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2268_04 : ~halts (TM_from_str "1RB1RE_1RC0LF_1LD1RB_1LE1LD_1RF0LD_0RG0RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_1RD1LB_1RE1RD_1LF0RD_0LG0LA_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2268_05 : ~halts (TM_from_str "1RB1RE_1RC0LF_1RD1RA_0LA0LF_1LB1RG_0LE0RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RF_1LD1LA_0RA0RF_1RB1LG_0RE0LC_0RB---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2268_06 : ~halts (TM_from_str "1RB1RE_1RC0RA_0LD1LE_1RE1LD_1RF0LC_1RG1RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LA_0RD1RE_1LE1RD_1LF0RC_1LG1LA_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2268_07 : ~halts (TM_from_str "1RB1RE_1RC0RC_1RD0RB_1LE1LF_0LG0LD_1RA0LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LC_1LD0LB_1RE1RF_0RG0RD_1LA0RF_---0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2268_08 : ~halts (TM_from_str "1RB1RE_1RC1RG_1LD0LB_0RA0LC_1RF0LE_1LF0RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LG_1RD0RB_0LA0RC_1LF0RE_1RF0LD_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2268_09 : ~halts (TM_from_str "1RB1RF_0LB1LC_1RD0LA_1LB1RE_1RC0RF_0RG---_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RB1RC_1LD0RA_1RB1LE_1LC0LF_0LG---_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2268_10 : ~halts (TM_from_str "1RB1RF_0LC---_1LD0RC_1LE0LE_1RA0LD_1LF0RG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1RD0LC_1RE0RE_1LA0RD_1RF0LG_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2268_11 : ~halts (TM_from_str "1RB1RF_0LC1RC_1RA1LD_1LE1LF_0RF---_1LB0LG_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC1LC_1LA1RD_1RE1RF_0LF---_1RB0RG_1RF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2268_12 : ~halts (TM_from_str "1RB1RF_0RC0LD_1RD0LA_1LE0LA_1RA1LD_0RB1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RD_1LD0RA_1RE0RA_1LA1RD_0LB1LG_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2268_13 : ~halts (TM_from_str "1RB1RF_0RC0LD_1RD0RB_0RE1LE_0LF1LG_1LD0LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RD_1LD0LB_0LE1RE_0RF1RG_1RD0RA_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2268_14 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD0RG_1LE1LA_1RD0LB_0RD0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RE_1RD0LG_1RE1RA_1LD0RB_0LD0LA_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2268_15 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD1RE_0LE0LB_1RA1RC_1RG1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RE_1RD1LE_0RE0RB_1LA1LC_1LG1RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2268_16 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD---_1LE1LF_1RB0LD_1LD0LG_0LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD---_1RE1RF_1LB0RD_1RD0RG_0RE1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2268_17 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD0RF_1LE0LE_1RB0LD_0LG0LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD0LF_1RE0RE_1LB0RD_0RG0RA_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2268_18 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD0RG_1LE0LE_1RB0LD_0LG0LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD0LG_1RE0RE_1LB0RD_0RG0RA_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2268_19 : ~halts (TM_from_str "1RB1RF_0RC0RF_1RD---_1LE0LF_0LF1LD_0RA0LG_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LF_1LD---_1RE0RF_0RF1RD_0LA0RG_0LD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2268_20 : ~halts (TM_from_str "1RB1RF_0RC1LB_1RD0LD_1LE1RC_0RA0LB_0RG1RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1RB_1LD0RD_1RE1LC_0LA0RB_0LG1LF_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2268_21 : ~halts (TM_from_str "1RB1RF_0RC1RA_1LD0LD_0LE0LG_1RA1LC_0RE0RC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LA_1RD0RD_0RE0RG_1LA1RC_0LE0LC_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2268_22 : ~halts (TM_from_str "1RB1RF_0RC1RB_1LD0RA_0LE---_1LG1LF_0LE0LC_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LB_1RD0LA_0RE---_1RG1RF_0RE0RC_1RA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2268_23 : ~halts (TM_from_str "1RB1RF_0RC1RC_1LD0LE_1LB0LG_1RA0RE_0LD---_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LC_1RD0RE_1RB0RG_1LA0LE_0RD---_1LB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2268_24 : ~halts (TM_from_str "1RB1RF_0RC1RE_0RD1RB_0LE---_1RF0RC_1LA1LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LE_0LD1LB_0RE---_1LF0LC_1RA1RG_0RF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
