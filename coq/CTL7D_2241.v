(* CTL7D_2241.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2241) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2241_00 : ~halts (TM_from_str "1RB0RE_1LC1LG_---0LD_1RE1LA_0RF0LB_1LA0RG_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RG_---0RD_1LE1RA_0LF0RB_1RA0LG_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2241_01 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RA1LD_0RE1LF_1RA0LB_1LG0LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LA1RD_0LE1RF_1LA0RB_1RG0RC_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2241_02 : ~halts (TM_from_str "1RB0RE_1LC1RB_1RA1LD_1LB0LC_0LG0RF_---0RC_1RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LB_1LA1RD_1RB0RC_0RG0LF_---0LC_1LE1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2241_03 : ~halts (TM_from_str "1RB0RE_1LC1RF_0LD1LB_0LE1LC_1RA0LB_0RC0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_0RD1RB_0RE1RC_1LA0RB_0LC0LG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2241_04 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LD0LB_0RA0LG_1RD1LF_0RB0RC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RD0RB_0LA0RG_1LD1RF_0LB0LC_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2241_05 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LE0LD_1LC0RG_1RA0LC_1RD0LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RE0RD_1RC0LG_1LA0RC_1LD0RB_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2241_06 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LE1RD_1LD0LE_1RA0LC_0LG1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RE1LD_1RD0RE_1LA0RC_0RG1LG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2241_07 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0RG_1LE1RF_0LF1LE_0RB0LF_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1LD0LG_1RE1LF_0RF1RE_0LB0RF_1RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2241_08 : ~halts (TM_from_str "1RB0RE_1RC0LB_0RD0RG_1LE1RF_0LE1LB_1RA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_0LD0LG_1RE1LF_0RE1RB_1LA1LG_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2241_09 : ~halts (TM_from_str "1RB0RE_1RC0LB_1RD1RE_1LC---_1RA1LF_0RC0LG_0LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RB_1LD1LE_1RC---_1LA1RF_0LC0RG_0RB1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2241_10 : ~halts (TM_from_str "1RB0RE_1RC0RA_1LD1RB_1RC0LE_0LA1LF_1LA0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1RD1LB_1LC0RE_0RA1RF_1RA0RG_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2241_11 : ~halts (TM_from_str "1RB0RE_1RC0RF_0RD0RG_1LE1LE_1LF0LD_1RB0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LF_0LD0LG_1RE1RE_1RF0RD_1LB0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2241_12 : ~halts (TM_from_str "1RB0RF_0LC---_1RC1LD_1LE1RA_0LC0LE_1LB1RG_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1LC1RD_1RE1LA_0RC0RE_1RB1LG_1RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2241_13 : ~halts (TM_from_str "1RB0RF_0LC0LA_1RE0RD_0LB---_1LE1RF_0LG1RG_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RA_1LE0LD_0RB---_1RE1LF_0RG1LG_1RB0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2241_14 : ~halts (TM_from_str "1RB0RF_0LC0RC_0LD1LC_1RE0LB_1RA---_1RE1RG_0RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LC_0RD1RC_1LE0RB_1LA---_1LE1LG_0LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2241_15 : ~halts (TM_from_str "1RB0RF_0LC1LC_1RD1LC_1RG1LE_---0LF_0RB0LD_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RC_1LD1RC_1LG1RE_---0RF_0LB0RD_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2241_16 : ~halts (TM_from_str "1RB0RF_0LC1LD_1LD1LB_1LE1LC_0RF0LB_1RG1RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RD_1RD1RB_1RE1RC_0LF0RB_1LG1LA_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2241_17 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0LG_1RE0LF_1RA1LF_1LC0LA_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1RD0RG_1LE0RF_1LA1RF_1RC0RA_0LD0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2241_18 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD1RE_1LB---_0RG1RA_1LF0RE_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RB_1RD1LE_1RB---_0LG1LA_1RF0LE_1RD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2241_19 : ~halts (TM_from_str "1RB0RF_0RC0LF_1LD---_1RE1LB_1LG0LA_1RD0LD_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RF_1RD---_1LE1RB_1RG0RA_1LD0RD_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2241_20 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LD_1RE1LG_1LF1LB_0LC1LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1LD0RD_1LE1RG_1RF1RB_0RC1RF_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2241_21 : ~halts (TM_from_str "1RB0RF_0RC1LC_1LD0LA_1LE0LG_1RA0LC_0RE0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RC_1RD0RA_1RE0RG_1LA0RC_0LE0LE_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2241_22 : ~halts (TM_from_str "1RB0RF_0RC1LD_0RD0RA_1LE0LG_1RF---_1LG1LF_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RD_0LD0LA_1RE0RG_1LF---_1RG1RF_1LC0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2241_23 : ~halts (TM_from_str "1RB0RF_0RC1RB_1RD1RA_0LE1LE_1RA1LD_---0RG_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LB_1LD1LA_0RE1RE_1LA1RD_---0LG_1RC0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2241_24 : ~halts (TM_from_str "1RB0RF_0RC1RE_0RD---_1LA1LE_1LF0LA_0RG0LD_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LE_0LD---_1RA1RE_1RF0RA_0LG0RD_0LA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
