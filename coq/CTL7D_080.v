(* CTL7D_080.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 80) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_080_00 : ~halts (TM_from_str "1RB0LG_1LB1LC_1LD0RD_1RE0RF_0RB0RC_0RD0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB1RC_1RD0LD_1LE0LF_0LB0LC_0LD0RG_0RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_080_01 : ~halts (TM_from_str "1RB0LG_1LC---_0LD0LC_1RE0RA_1RF0RC_1RA1LD_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC---_0RD0RC_1LE0LA_1LF0LC_1LA1RD_1LD0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_080_02 : ~halts (TM_from_str "1RB0LG_1LC0LD_1LA0LB_1LA1RE_0RF---_1RA0RD_0LB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_1RA0RB_1RA1LE_0LF---_1LA0LD_0RB1RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_080_03 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RE0LD_1LC1LG_---1RF_1RB1RC_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_0LE0RD_1RC1RG_---1LF_1LB1LC_1RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_080_04 : ~halts (TM_from_str "1RB0LG_1LC0RA_0RF0RD_---0LE_1LF1LE_1LC1LA_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_0LF0LD_---0RE_1RF1RE_1RC1RA_1LC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_080_05 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LA1RD_0RC1LE_1RA0LF_0LD---_0RD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RA1LD_0LC1RE_1LA0RF_0RD---_0LD1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_080_06 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LE0RD_0LE0RB_0LF0LC_1RG---_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RE0LD_0RE0LB_0RF0RC_1LG---_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_080_07 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LE0RD_0LE0RB_1LF0LC_0LG---_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RE0LD_0RE0LB_1RF0RC_0RG---_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_080_08 : ~halts (TM_from_str "1RB0LG_1LC0RA_1LF0LD_1LE---_0RB0LC_0LA0LC_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1RF0RD_1RE---_0LB0RC_0RA0RC_1LE0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_080_09 : ~halts (TM_from_str "1RB0LG_1LC0RA_1RA0LD_0LE---_0RF1LC_1LA1RE_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LA_1LA0RD_0RE---_0LF1RC_1RA1LE_0LE1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_080_10 : ~halts (TM_from_str "1RB0LG_1LC0RC_0RE0RD_---0LB_1RE1RF_1LA0LF_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_0LE0LD_---0RB_1LE1LF_1RA0RF_1RB0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_080_11 : ~halts (TM_from_str "1RB0LG_1LC0RC_1LD1RC_---0LE_1RF1LE_0RA0RG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1RD1LC_---0RE_1LF1RE_0LA0LG_0RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_080_12 : ~halts (TM_from_str "1RB0LG_1LC0RC_1LD1RC_---0LE_1RF1LE_0RA1RB_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LC_1RD1LC_---0RE_1LF1RE_0LA1LB_0RA1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_080_13 : ~halts (TM_from_str "1RB0LG_1LC0RD_---1RB_1RE1RE_1RF1LE_1LA0RC_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_---1LB_1LE1LE_1LF1RE_1RA0LC_0RA1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_080_14 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LE0RB_1RC1LA_1LA0LF_0RG---_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_0RE0LB_1LC1RA_1RA0RF_0LG---_0LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_080_15 : ~halts (TM_from_str "1RB0LG_1LC0RD_0LE0RB_1RC1LA_1LA1LF_0RC---_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_0RE0LB_1LC1RA_1RA1RF_0LC---_0LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_080_16 : ~halts (TM_from_str "1RB0LG_1LC0RD_0RD1LB_0RF0LE_1LA---_1RB1RC_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_0LD1RB_0LF0RE_1RA---_1LB1LC_0RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_080_17 : ~halts (TM_from_str "1RB0LG_1LC0RE_---0LD_1LE0LA_1RB1RF_0RB1LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_---0RD_1RE0RA_1LB1LF_0LB1RD_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_080_18 : ~halts (TM_from_str "1RB0LG_1LC0RE_---0LD_1LE0LA_1RB1RF_0RB1LG_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_---0RD_1RE0RA_1LB1LF_0LB1RG_0RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_080_19 : ~halts (TM_from_str "1RB0LG_1LC0RF_---1LD_1LE0LA_0LF1LB_1RA1RB_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_---1RD_1RE0RA_0RF1RB_1LA1LB_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_080_20 : ~halts (TM_from_str "1RB0LG_1LC0RF_---1LD_1LE0LB_0LF0RG_1RD1RA_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_---1RD_1RE0RB_0RF0LG_1LD1LA_1RA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_080_21 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LD0LD_1LE0LA_0RB0RG_1RB1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_1RD0RD_1RE0RA_0LB0LG_1LB1LF_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_080_22 : ~halts (TM_from_str "1RB0LG_1LC0RG_0LA1LD_0RD0RE_0RB1RF_1LA0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LG_0RA1RD_0LD0LE_0LB1LF_1RA0LE_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_080_23 : ~halts (TM_from_str "1RB0LG_1LC0RG_0LA1LD_0RE0RF_1LA0RF_0RB1RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LG_0RA1RD_0LE0LF_1RA0LF_0LB1LE_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_080_24 : ~halts (TM_from_str "1RB0LG_1LC0RG_0LA1RD_0RE1LD_1LA0RF_0RB1RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LG_0RA1LD_0LE1RD_1RA0LF_0LB1LE_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
