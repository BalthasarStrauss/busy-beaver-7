(* CTL7D_5687.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5687) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5687_00 : ~halts (TM_from_str "1RB1LD_1RC---_1LA0LA_0LA1RE_0RE0RF_1LG0RB_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1RA0RA_0RA1LE_0LE0LF_1RG0LB_0RG0RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5687_01 : ~halts (TM_from_str "1RB1LD_1RC0LA_1RD0RB_0LE0RG_1LF1RE_0RC1LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RA_1LD0LB_0RE0LG_1RF1LE_0LC1RA_---1LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5687_02 : ~halts (TM_from_str "1RB1LD_1RC0LB_1LA0RE_0RF1LB_---0LD_1RA0RG_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RB_1RA0LE_0LF1RB_---0RD_1LA0LG_1LB1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5687_03 : ~halts (TM_from_str "1RB1LD_1RC0LG_1RD1RD_1LE1LA_1LD0RF_0RD1RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RG_1LD1LD_1RE1RA_1RD0LF_0LD1LF_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5687_04 : ~halts (TM_from_str "1RB1LD_1RC0RC_0LA0RB_1LE0LD_0RB0LF_0LA1LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LC_0RA0LB_1RE0RD_0LB0RF_0RA1RG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5687_05 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LC_1RG0LE_1RA1RF_0RC---_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RC_1LG0RE_1LA1LF_0LC---_0LF0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5687_06 : ~halts (TM_from_str "1RB1LE_0LB0RC_0RD1RE_0RE1RD_1LF1LG_1LC---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RB0LC_0LD1LE_0LE1LD_1RF1RG_1RC---_1RA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5687_07 : ~halts (TM_from_str "1RB1LE_0LC---_0RC1RD_1LA0RF_1LB0LG_0RE1LF_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC---_0LC1LD_1RA0LF_1RB0RG_0LE1RF_1LF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5687_08 : ~halts (TM_from_str "1RB1LE_0RC---_1RD0LB_1LA1RD_1LC0LF_1LG0RF_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD0RB_1RA1LD_1RC0RF_1RG0LF_0RA0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5687_09 : ~halts (TM_from_str "1RB1LE_0RC0LF_1LD0RB_1LA0LC_0LC0LG_1LA1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RF_1RD0LB_1RA0RC_0RC0RG_1RA1LA_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5687_10 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD1RB_0LA---_0LF0LB_1LG0LD_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD1LB_0RA---_0RF0RB_1RG0RD_1RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5687_11 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LA0RB_1LC1RC_0LG1LF_0LD---_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RA0LB_1RC1LC_0RG1RF_0RD---_0RD0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5687_12 : ~halts (TM_from_str "1RB1LE_0RC0RD_1RD1RD_1LA1RD_1LC1LF_0LG0LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1LD1LD_1RA1LD_1RC1RF_0RG0RA_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5687_13 : ~halts (TM_from_str "1RB1LE_0RC1LC_0LD0RD_1LA1RD_1LF1LG_0RD---_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RC_0RD0LD_1RA1LD_1RF1RG_0LD---_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5687_14 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LA1RC_---0RC_1LC1LF_0LG0LA_1RD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RD_1RA1LC_---0LC_1RC1RF_0RG0RA_1LD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5687_15 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD1LE_1LC0LG_0RF0LA_0RB1RF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD1RE_1RC0RG_0LF0RA_0LB1LF_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5687_16 : ~halts (TM_from_str "1RB1LE_1LC0RA_0RB0LD_1LA0LE_0LF0RG_0LC1RC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_0LB0RD_1RA0RE_0RF0LG_0RC1LC_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5687_17 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LF1LD_1LA0RC_1RF---_0LB0RG_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1RF1RD_1RA0LC_1LF---_0RB0LG_1RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5687_18 : ~halts (TM_from_str "1RB1LE_1LC0RB_1LG0LD_1RE0RF_0RE0LF_1RB---_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LB_1RG0RD_1LE0LF_0LE0RF_1LB---_0RC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5687_19 : ~halts (TM_from_str "1RB1LE_1LC1RB_0RB1LD_1RB0LA_0LC1LF_0RG0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_0LB1RD_1LB0RA_0RC1RF_0LG0RG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5687_20 : ~halts (TM_from_str "1RB1LE_1LC1RB_0RC1LD_1RB0LA_0LC1LF_0RG0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LB_0LC1RD_1LB0RA_0RC1RF_0LG0RG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5687_21 : ~halts (TM_from_str "1RB1LE_1RC0LD_1RD0LE_1LA1LF_---1RB_0RG0LG_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RD_1LD0RE_1RA1RF_---1LB_0LG0RG_1RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5687_22 : ~halts (TM_from_str "1RB1LE_1RC0RE_1LD0RC_0LE0LA_0RB1LF_0LD0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LE_1RD0LC_0RE0RA_0LB1RF_0RD0RG_1RF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5687_23 : ~halts (TM_from_str "1RB1LE_1RC1LA_1RD1LC_1LB1RF_---1LB_0RC0LG_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RA_1LD1RC_1RB1LF_---1RB_0LC0RG_0LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5687_24 : ~halts (TM_from_str "1RB1LE_1RC1LG_1LD0RC_0LA0LE_1RA1LF_0LB0LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC1RG_1RD0LC_0RA0RE_1LA1RF_0RB0RD_---1RC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
