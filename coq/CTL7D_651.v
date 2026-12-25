(* CTL7D_651.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 651) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_651_00 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LD0LC_1RA0RG_1LF1LB_1RF0RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1RD0RC_1LA0LG_1RF1RB_1LF0LC_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_651_01 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LD0LD_1LE0LF_1RA0LB_0LA---_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1RD0RD_1RE0RF_1LA0RB_0RA---_1LB1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_651_02 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LE0LD_0LB1RF_1RA0LC_0LE---_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1RE0RD_0RB1LF_1LA0RC_0RE---_0LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_651_03 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RA0LD_0LB0RF_0LA0RD_1LB1RA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1LA0RD_0RB0LF_0RA0LD_1RB1LA_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_651_04 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RA0LD_0LB0RF_0LA0RD_1LB1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1LA0RD_0RB0LF_0RA0LD_1RB1LA_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_651_05 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RA0LD_1LB1LC_0RC1RF_1RC---_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1LA0RD_1RB1RC_0LC1LF_1LC---_0LC0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_651_06 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RA1LD_0RA1LB_1RF0LB_0LG1LC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1LA1RD_0LA1RB_1LF0RB_0RG1RC_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_651_07 : ~halts (TM_from_str "1RB0RE_1LC0RG_1RD0LC_1LE---_1RD1LF_1LG0RB_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_1LD0RC_1RE---_1LD1RF_1RG0LB_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_651_08 : ~halts (TM_from_str "1RB0RE_1LC1LA_---0LD_1LE0LF_1RA1RE_1LD0LG_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RA_---0RD_1RE0RF_1LA1LE_1RD0RG_1RD1RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_651_09 : ~halts (TM_from_str "1RB0RE_1LC1LA_---0LD_1RA0LF_1LG1RF_1RG1LC_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RA_---0RD_1LA0RF_1RG1LF_1LG1RC_0RA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_651_10 : ~halts (TM_from_str "1RB0RE_1LC1LA_0LA0LD_1RA0LF_0LF1RF_0RB0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RA_0RA0RD_1LA0RF_0RF1LF_0LB0RG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_651_11 : ~halts (TM_from_str "1RB0RE_1LC1LA_0LA0LD_1RA0LF_1LC1RF_0RB0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RA_0RA0RD_1LA0RF_1RC1LF_0LB0RG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_651_12 : ~halts (TM_from_str "1RB0RE_1LC1LA_0LA0LD_1RA0LF_1LC1RF_0RE0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RA_0RA0RD_1LA0RF_1RC1LF_0LE0RG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_651_13 : ~halts (TM_from_str "1RB0RE_1LC1LB_---1LD_1RE0LE_1RA0LF_0RD1LG_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_---1RD_1LE0RE_1LA0RF_0LD1RG_1RE1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_651_14 : ~halts (TM_from_str "1RB0RE_1LC1LB_---1LD_1RE1LA_1RA0LF_0RD1LG_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_---1RD_1LE1RA_1LA0RF_0LD1RG_1RE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_651_15 : ~halts (TM_from_str "1RB0RE_1LC1LB_---1LD_1RE1LA_1RA0LF_0RD1LG_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_---1RD_1LE1RA_1LA0RF_0LD1RG_1RE1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_651_16 : ~halts (TM_from_str "1RB0RE_1LC1LB_---1LD_1RE1LA_1RA0LF_0RD1LG_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_---1RD_1LE1RA_1LA0RF_0LD1RG_1RE1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_651_17 : ~halts (TM_from_str "1RB0RE_1LC1LB_0LD0LC_1LE1RG_1RF---_1RC0RD_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_0RD0RC_1RE1LG_1LF---_1LC0LD_1LA1LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_651_18 : ~halts (TM_from_str "1RB0RE_1LC1LB_0RC0LD_1LE0LF_1RA1LE_1LG1LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_0LC0RD_1RE0RF_1LA1RE_1RG1RC_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_651_19 : ~halts (TM_from_str "1RB0RE_1LC1LB_0RD0LC_1RB1RA_---1RF_1RG1RE_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_0LD0RC_1LB1LA_---1LF_1LG1LE_1LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_651_20 : ~halts (TM_from_str "1RB0RE_1LC1LB_0RD0LC_1RB1RA_---1RF_1RG1RF_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_0LD0RC_1LB1LA_---1LF_1LG1LF_1LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_651_21 : ~halts (TM_from_str "1RB0RE_1LC1LB_1LD0LC_1RA1RD_1RF1RG_1RB1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1RD0RC_1LA1LD_1LF1LG_1LB1LF_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_651_22 : ~halts (TM_from_str "1RB0RE_1LC1LB_1LD0LC_1RE0LG_---0RF_1LA1RF_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1RD0RC_1LE0RG_---0LF_1RA1LF_0LC1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_651_23 : ~halts (TM_from_str "1RB0RE_1LC1LB_1LD0LC_1RE0LG_---0RF_1LA1RF_1RG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1RD0RC_1LE0RG_---0LF_1RA1LF_1LG1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_651_24 : ~halts (TM_from_str "1RB0RE_1LC1LB_1LD0LD_0RA0RF_1RD1RA_1RG0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1RD0RD_0LA0LF_1LD1LA_1LG0RB_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
