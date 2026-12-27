(* CTL7D_5651.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5651) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5651_00 : ~halts (TM_from_str "1RB0RC_1LB1LA_0RE1RD_1LF1RC_1RD---_0RA0LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB1RA_0LE1LD_1RF1LC_1LD---_0LA0RG_0RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5651_01 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RD1RA_1LE1RA_0RB0LF_0LE0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_1LD1LA_1RE1LA_0LB0RF_0RE0RD_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5651_02 : ~halts (TM_from_str "1RB0RC_1LC1RD_0LE0LD_0RB1RB_0RF1LG_0RB---_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_0RE0RD_0LB1LB_0LF1RG_0LB---_1RE1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5651_03 : ~halts (TM_from_str "1RB0RC_1LC1RF_0LD1LC_0RE1LD_1RB1RG_1RE1RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LF_0RD1RC_0LE1RD_1LB1LG_1LE1LA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5651_04 : ~halts (TM_from_str "1RB0RC_1LC1RG_1LE1LD_0RA1LF_1RD---_1LC0LG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LG_1RE1RD_0LA1RF_1LD---_1RC0RG_1LA0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5651_05 : ~halts (TM_from_str "1RB0RC_1RC1RC_1LD1RC_0LG1LE_1RA1LF_0LB0LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LC_1RD1LC_0RG1RE_1LA1RF_0RB0RD_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5651_06 : ~halts (TM_from_str "1RB0RD_1LC---_0LC1RA_1LE0RF_1RF0LC_1RD0RG_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0RC1LA_1RE0LF_1LF0RC_1LD0LG_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5651_07 : ~halts (TM_from_str "1RB0RD_1LC0RE_0LC1RA_1LA0RG_1LE0RF_---0RD_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_0RC1LA_1RA0LG_1RE0LF_---0LD_0LB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5651_08 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LB1RA_0RB0RB_0RF0RD_1LG---_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RB1LA_0LB0LB_0LF0LD_1RG---_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5651_09 : ~halts (TM_from_str "1RB0RD_1LC1LF_0LC1RA_1LE0RE_0RB0RG_1RE---_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RF_0RC1LA_1RE0LE_0LB0LG_1LE---_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5651_10 : ~halts (TM_from_str "1RB0RD_1LC1RD_1LA0LB_1LB0RE_1RF0LE_0RD0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LD_1RA0RB_1RB0LE_1LF0RE_0LD0LG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5651_11 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LA0LD_1RE1LG_0RF---_1RB1RF_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_0RA0RD_1LE1RG_0LF---_1LB1LF_1RB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5651_12 : ~halts (TM_from_str "1RB0RD_1RC0LD_1RD0RC_1LE1RC_1LF1LD_0LG1LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RD_1LD0LC_1RE1LC_1RF1RD_0RG1RA_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5651_13 : ~halts (TM_from_str "1RB0RD_1RC0LF_1LD1RC_1LB0RE_---1RD_1LG0LF_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RF_1RD1LC_1RB0LE_---1LD_1RG0RF_0LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5651_14 : ~halts (TM_from_str "1RB0RD_1RC0RD_0LD0LG_1RF0LE_0RE1LF_1RA0LC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LD_0RD0RG_1LF0RE_0LE1RF_1LA0RC_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5651_15 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LA0LC_0RE1RD_1LF1RG_1LC1RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LF_1RA0RC_0LE1LD_1RF1LG_1RC1LF_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5651_16 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LA0RB_0LE1LD_0LE1RA_1LF0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LF_1RA0LB_0RE1RD_0RE1LA_1RF0LG_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5651_17 : ~halts (TM_from_str "1RB0RD_1RC1LE_0RD1RF_1LA0LA_---0LF_0RB0LG_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RE_0LD1LF_1RA0RA_---0RF_0LB0RG_0RG0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5651_18 : ~halts (TM_from_str "1RB0RD_1RC1LE_0RD1RF_1LA0LA_---0LF_0RB0LG_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RE_0LD1LF_1RA0RA_---0RF_0LB0RG_1RC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5651_19 : ~halts (TM_from_str "1RB0RE_0RC0RE_1LD---_0LD1RA_1LE0RF_1RA0RG_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LE_1RD---_0RD1LA_1RE0LF_1LA0LG_1RF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5651_20 : ~halts (TM_from_str "1RB0RE_0RC1LA_1LD---_0LD1RA_1LG0RF_0RB0RG_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RA_1RD---_0RD1LA_1RG0LF_0LB0LG_1RG0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5651_21 : ~halts (TM_from_str "1RB0RE_1LC0LB_0RA0LD_0LB0LF_0RF---_1RG1RA_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_0LA0RD_0RB0RF_0LF---_1LG1LA_1RC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5651_22 : ~halts (TM_from_str "1RB0RE_1LC0LB_1LF1LD_0RA0RC_0RB1RE_1LG1LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1RF1RD_0LA0LC_0LB1LE_1RG1RB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5651_23 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RA1LD_1LE1RB_1RF1RC_0RA0RG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1LA1RD_1RE1LB_1LF1LC_0LA0LG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5651_24 : ~halts (TM_from_str "1RB0RE_1LC1LD_0RD0LB_1LE0RA_1LF1RD_1LG0LF_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RD_0LD0RB_1RE0LA_1RF1LD_1RG0RF_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
