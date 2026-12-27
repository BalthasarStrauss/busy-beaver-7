(* CTL7D_5968.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5968) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5968_00 : ~halts (TM_from_str "1RB1LC_1LA0RF_1LD0LA_1RE0RD_---0RB_1RG1LA_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LF_1RD0RA_1LE0LD_---0LB_1LG1RA_0RC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5968_01 : ~halts (TM_from_str "1RB1LC_1LC1RB_0LF1LD_0LE0LG_0RB---_1RG0RG_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LB_0RF1RD_0RE0RG_0LB---_1LG0LG_0LF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5968_02 : ~halts (TM_from_str "1RB1LC_1RC1RD_1LA0LC_1LE0RD_1RF0RF_---1RG_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LD_1RA0RC_1RE0LD_1LF0LF_---1LG_1LC0LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5968_03 : ~halts (TM_from_str "1RB1LC_1RC1RD_1LD0LG_1RB0LE_0RD1LF_1LA1LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LD_1RD0RG_1LB0RE_0LD1RF_1RA1RE_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5968_04 : ~halts (TM_from_str "1RB1LD_0RC0RG_0LD---_1LE0LF_1RB1RA_0RE1LA_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LG_0RD---_1RE0RF_1LB1LA_0LE1RA_1LE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5968_05 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LA1RE_0RB0LA_1RF1RB_---1LG_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LC_1RA1LE_0LB0RA_1LF1LB_---1RG_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5968_06 : ~halts (TM_from_str "1RB1LD_1LC0LB_0RD1LB_1RA0RE_1RF1RD_1RD1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RB_0LD1RB_1LA0LE_1LF1LD_1LD1LG_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5968_07 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LA1RC_0LE0LA_1RA0RF_1RG1RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_1RA1LC_0RE0RA_1LA0LF_1LG1LC_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5968_08 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RE1LA_1LF0LC_0RE0RB_0LB0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1LE1RA_1RF0RC_0LE0LB_0RB0RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5968_09 : ~halts (TM_from_str "1RB1LD_1LC1RF_0LD1LC_0RE0LC_0RA1RE_---1RG_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_0RD1RC_0LE0RC_0LA1LE_---1LG_0RC0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5968_10 : ~halts (TM_from_str "1RB1LD_1RC0RC_0RD1LF_1RE0LC_1LC1RD_1LG1LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_0LD1RF_1LE0RC_1RC1LD_1RG1RA_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5968_11 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LC_0LE1RE_1RG0LC_1RG1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RC_0RE1LE_1LG0RC_1LG1LA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5968_12 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA1RC_1LE0LA_1RB1LG_---0RB_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA1LC_1RE0RA_1LB1RG_---0LB_1LD0LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5968_13 : ~halts (TM_from_str "1RB1LD_1RC1LB_1LA0RB_1LF0LE_1LC0LG_---1RA_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RB_1RA0LB_1RF0RE_1RC0RG_---1LA_0RA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5968_14 : ~halts (TM_from_str "1RB1LD_1RC1LF_1LA0RA_0RC1RE_0LB0LE_1RG1LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RF_1RA0LA_0LC1LE_0RB0RE_1LG1RB_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5968_15 : ~halts (TM_from_str "1RB1LD_1RC1RB_1LA0RC_0LC1LE_1LF0LG_1LD---_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1RA0LC_0RC1RE_1RF0RG_1RD---_0LA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5968_16 : ~halts (TM_from_str "1RB1LE_0LC0RE_1RD1LC_0RF0LB_0RD---_1RG0LG_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LE_1LD1RC_0LF0RB_0LD---_1LG0RG_1RA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5968_17 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0RB_1LE1RG_0LF0LE_0LA0RB_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0LB_1RE1LG_0RF0RE_0RA0LB_0RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5968_18 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1RG_0RE0RE_0RF0LC_1LF1RA_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD1LG_0LE0LE_0LF0RC_1RF1LA_0RG0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5968_19 : ~halts (TM_from_str "1RB1LE_0RC0LA_1RD---_1LA1RG_0RF0LF_1RC0LB_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RA_1LD---_1RA1LG_0LF0RF_1LC0RB_0RG1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5968_20 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LA1RC_1LE0LG_1LF0LA_0RC0LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RA1LC_1RE0RG_1RF0RA_0LC0RD_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5968_21 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD---_0RA0RG_0LE1RA_1LF0RD_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD---_0LA0LG_0RE1LA_1RF0LD_1LC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5968_22 : ~halts (TM_from_str "1RB1LE_0RC1RF_1LC0RD_0LE1RD_---0LF_1RA1LG_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LF_1RC0LD_0RE1LD_---0RF_1LA1RG_1LA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5968_23 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RB0LD_1LA1LG_0LF0RB_0LC1RC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_0LB0RD_1RA1RG_0RF0LB_0RC1LC_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5968_24 : ~halts (TM_from_str "1RB1LE_1LC1LA_1RE1LD_0RE0LG_---0RF_0RG1RF_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RA_1LE1RD_0LE0RG_---0LF_0LG1LF_1RB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
