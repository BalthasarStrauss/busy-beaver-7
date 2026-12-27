(* CTL7D_5939.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5939) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5939_00 : ~halts (TM_from_str "1RB1LB_1LC0LD_1LF0RB_0RE1LG_0RC1RE_1LD1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RD_1RF0LB_0LE1RG_0LC1LE_1RD1LA_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5939_01 : ~halts (TM_from_str "1RB1LB_1LC0LF_1LD0RC_1RE0LA_1LG1RC_---0LD_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RF_1RD0LC_1LE0RA_1RG1LC_---0RD_0LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5939_02 : ~halts (TM_from_str "1RB1LB_1LC0RE_0RF0LD_1LA0RG_1RF1RB_---1RG_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_0LF0RD_1RA0LG_1LF1LB_---1LG_1RB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5939_03 : ~halts (TM_from_str "1RB1LB_1LC0RF_0LD0RA_0RE0LB_1RA0RG_1RE0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LF_0RD0LA_0LE0RB_1LA0LG_1LE0RC_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5939_04 : ~halts (TM_from_str "1RB1LB_1LC1RE_---1LD_1LA1RE_1RF0LB_1LG0RE_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_---1RD_1RA1LE_1LF0RB_1RG0LE_0RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5939_05 : ~halts (TM_from_str "1RB1LB_1RC0RB_1RD1LF_1RE1RD_1LF0LE_---1LG_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_1LD1RF_1LE1LD_1RF0RE_---1RG_1RA0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5939_06 : ~halts (TM_from_str "1RB1LB_1RC1LA_0RD0RC_1LE0RF_0LE0RB_0RG---_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RA_0LD0LC_1RE0LF_0RE0LB_0LG---_1RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5939_07 : ~halts (TM_from_str "1RB1LC_0LA0LA_1LD0LC_0RE0RG_1LA1RF_1RD1RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RA_1RD0RC_0LE0LG_1RA1LF_1LD1LE_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5939_08 : ~halts (TM_from_str "1RB1LC_0LC0RC_0RA1RD_1LE0RD_1LG1LF_1RA---_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LC_0LA1LD_1RE0LD_1RG1RF_1LA---_0RE1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5939_09 : ~halts (TM_from_str "1RB1LC_0RC1RD_0RD0RF_1LE1LG_0LE1RA_1LF0RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LD_0LD0LF_1RE1RG_0RE1LA_1RF0LB_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5939_10 : ~halts (TM_from_str "1RB1LC_0RC1RE_1LD0RE_0RA1LA_---0RF_1RA0LG_1LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LE_1RD0LE_0LA1RA_---0LF_1LA0RG_1RG1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5939_11 : ~halts (TM_from_str "1RB1LC_1LA0LD_1LD0LB_1RA1LE_1RE0RF_1RG0RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RD_1RD0RB_1LA1RE_1LE0LF_1LG0LD_0LB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5939_12 : ~halts (TM_from_str "1RB1LC_1LC0RA_0RD1LD_1LE0LG_0LF---_0RF1RB_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LA_0LD1RD_1RE0RG_0RF---_0LF1LB_1LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5939_13 : ~halts (TM_from_str "1RB1LC_1LC1RB_0LF1LD_0LE0LG_0RB---_1RG0RG_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LB_0RF1RD_0RE0RG_0LB---_1LG0LG_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5939_14 : ~halts (TM_from_str "1RB1LC_1LC1RB_0LG1LD_0LE0LF_0RA---_0RD1LA_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LB_0RG1RD_0RE0RF_0LA---_0LD1RA_1LF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5939_15 : ~halts (TM_from_str "1RB1LC_1LC1RB_0LG1LD_1LE0LF_0RD---_0RB1LA_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LB_0RG1RD_1RE0RF_0LD---_0LB1RA_1LF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5939_16 : ~halts (TM_from_str "1RB1LC_1RC1RB_0LD0RA_---1LE_0RE1LF_0LG0LC_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LB_0RD0LA_---1RE_0LE1RF_0RG0RC_0LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5939_17 : ~halts (TM_from_str "1RB1LD_0LC0LB_0RF1RD_1RE1RG_1LF0RA_0RD1LB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0RB_0LF1LD_1LE1LG_1RF0LA_0LD1RB_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5939_18 : ~halts (TM_from_str "1RB1LD_0LC0RD_1LE1LA_1RE1RG_0RB0LF_1LE1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LD_1RE1RA_1LE1LG_0LB0RF_1RE1RC_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5939_19 : ~halts (TM_from_str "1RB1LD_0RC---_1RD1LG_0RE0LF_1RF1RE_1LC0LA_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1LD1RG_0LE0RF_1LF1LE_1RC0RA_1RA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5939_20 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LA1RF_0RE0LE_1LC1LB_0RD1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1RA1LF_0LE0RE_1RC1RB_0LD1LG_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5939_21 : ~halts (TM_from_str "1RB1LD_0RC0RG_0LD---_1LE0LF_1RB1RA_0RA1LA_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LG_0RD---_1RE0RF_1LB1LA_0LA1RA_1LE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5939_22 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD1LA_0RE0LF_1LE1RA_1RC0LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LG_0LD1RA_0LE0RF_1RE1LA_1LC0RA_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5939_23 : ~halts (TM_from_str "1RB1LD_0RC1LD_1LB1RC_1LC0LE_0LF1RF_1LG0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RD_1RB1LC_1RC0RE_0RF1LF_1RG0LA_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5939_24 : ~halts (TM_from_str "1RB1LD_0RC1LE_1LD---_0RB0RF_0LE1RA_1LG0RD_1LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RE_1RD---_0LB0LF_0RE1LA_1RG0LD_1RF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
