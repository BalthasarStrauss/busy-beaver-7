(* CTL7D_2193.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2193) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2193_00 : ~halts (TM_from_str "1RB1LF_1RC0RF_1LD1LC_1LA0LE_1RA0LC_1RG0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LF_1RD1RC_1RA0RE_1LA0RC_1LG0LA_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2193_01 : ~halts (TM_from_str "1RB1LF_1RC0RG_0RD0LG_0RE1RE_0LE1RF_1LA0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_0LD0RG_0LE1LE_0RE1LF_1RA0RA_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2193_02 : ~halts (TM_from_str "1RB1LF_1RC1RB_1RD0RG_1RE0LD_1LA0LF_1LD0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LB_1LD0LG_1LE0RD_1RA0RF_1RD0LA_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2193_03 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD0LG_1LE1LD_0RA0LC_1RG1RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD0RG_1RE1RD_0LA0RC_1LG1LE_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2193_04 : ~halts (TM_from_str "1RB1LF_1RC1RC_1RD0LG_0LE0LE_1LF1LE_1RG1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1LD0RG_0RE0RE_1RF1RE_1LG1RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2193_05 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD---_1RE0LG_1LA0RA_1RE0LG_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1LD---_1LE0RG_1RA0LA_1LE0RG_0RB0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2193_06 : ~halts (TM_from_str "1RB1LF_1RC1RE_1RD---_1RE0LG_1LF0RA_1RE1LD_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1LD---_1LE0RG_1RF0LA_1LE1RD_0RB0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2193_07 : ~halts (TM_from_str "1RB1LF_1RC1RF_1RD1LE_1LE1RG_1LC1LF_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_1LD1RE_1RE1LG_1RC1RF_1LG0RC_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2193_08 : ~halts (TM_from_str "1RB1LG_0LC0LB_1RD1LB_0LE1RF_0LG1RC_1LC0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RB_1LD1RB_0RE1LF_0RG1LC_1RC0LD_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2193_09 : ~halts (TM_from_str "1RB1LG_0RC0LA_1RD1LE_0LC---_1LF0LC_1RA0LE_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RA_1LD1RE_0RC---_1RF0RC_1LA0RE_0LF1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2193_10 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD1RA_1LE---_1LA1LF_1RA1LE_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_1LD1LA_1RE---_1RA1RF_1LA1RE_1RF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2193_11 : ~halts (TM_from_str "1RB1LG_0RC0RA_1RD0LD_1LE0RB_0RF0LF_1LC1LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LA_1LD0RD_1RE0LB_0LF0RF_1RC1RA_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2193_12 : ~halts (TM_from_str "1RB1LG_0RC0RF_0LD1RD_1LE0RB_0LF1LD_1RB0LA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_0RD1LD_1RE0LB_0RF1RD_1LB0RA_1RE---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2193_13 : ~halts (TM_from_str "1RB1LG_0RC1RC_0RD0RE_1RE0RG_0RF1LA_0LG---_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LC_0LD0LE_1LE0LG_0LF1RA_0RG---_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2193_14 : ~halts (TM_from_str "1RB1LG_0RC1RC_1RD0LA_1LE0RF_1LB0LD_1LD0RB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LC_1LD0RA_1RE0LF_1RB0RD_1RD0LB_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2193_15 : ~halts (TM_from_str "1RB1LG_0RC1RE_1LC0LD_1LA0RA_1RF0RG_---1RD_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LE_1RC0RD_1RA0LA_1LF0LG_---1LD_1LF0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2193_16 : ~halts (TM_from_str "1RB1LG_1LB1LC_1LD0LC_1RE1LA_---0RF_1LD1RF_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RB1RC_1RD0RC_1LE1RA_---0LF_1RD1LF_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2193_17 : ~halts (TM_from_str "1RB1LG_1LC0LF_0LE0LD_1LB0RD_1RA0LA_---0RE_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_0RE0RD_1RB0LD_1LA0RA_---0LE_0LD0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2193_18 : ~halts (TM_from_str "1RB1LG_1LC0LG_1LD0LB_0RE1RD_1LF1RE_1RA0LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RG_1RD0RB_0LE1LD_1RF1LE_1LA0RD_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2193_19 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LG0LD_1LE---_0RF0LF_0LC0RB_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RG0RD_1RE---_0LF0RF_0RC0LB_1LF1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2193_20 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RB1RD_1RB1LE_0LF1LD_1RC0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LB1LD_1LB1RE_0RF1RD_1LC0RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2193_21 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RF1RD_0RC0RE_1LA0LF_1LE0LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LF1LD_0LC0LE_1RA0RF_1RE0RE_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2193_22 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LA0LB_1RE1LD_0LE0RF_1RB0LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_1RA0RB_1LE1RD_0RE0LF_1LB0RE_0RC---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2193_23 : ~halts (TM_from_str "1RB1LG_1LC1RC_0RE0RD_---1LA_1RF0RG_1LA1LA_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LC_0LE0LD_---1RA_1LF0LG_1RA1RA_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2193_24 : ~halts (TM_from_str "1RB1LG_1LC1RE_1LD0LC_1LA1LF_1RA0RB_1RG0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LE_1RD0RC_1RA1RF_1LA0LB_1LG0RD_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
