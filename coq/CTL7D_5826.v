(* CTL7D_5826.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5826) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5826_00 : ~halts (TM_from_str "1RB0LA_1RC0LD_1LD0RF_1RG0LE_0RG1LF_1LG0LB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RD_1RD0LF_1LG0RE_0LG1RF_1RG0RB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5826_01 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RA1LD_0LE0LC_0LF1LE_1RC0LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_1LA1RD_0RE0RC_0RF1RE_1LC0RB_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5826_02 : ~halts (TM_from_str "1RB0LB_0LC1RF_---1LD_0LE1LC_1LA0RF_1RE0LG_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LF_---1RD_0RE1RC_1RA0LF_1LE0RG_0LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5826_03 : ~halts (TM_from_str "1RB0LB_0RC1LB_0RD0LC_0RE---_1LF1RE_1LD1LG_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RB_0LD0RC_0LE---_1RF1LE_1RD1RG_0RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5826_04 : ~halts (TM_from_str "1RB0LB_1LA1RC_0RD---_0LF0RE_1RD0RC_1LG1LF_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA1LC_0LD---_0RF0LE_1LD0LC_1RG1RF_0RD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5826_05 : ~halts (TM_from_str "1RB0LB_1LC1LA_1LD1RC_1LF0RE_1LB0RE_0LA0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_1RD1LC_1RF0LE_1RB0LE_0RA0RG_---1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5826_06 : ~halts (TM_from_str "1RB0LB_1LC1LE_1RD0RC_1LA1RC_---0LF_1LG0LA_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RE_1LD0LC_1RA1LC_---0RF_1RG0RA_1RC0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5826_07 : ~halts (TM_from_str "1RB0LB_1LC1RE_0LG1LD_0RB0LD_0RA0LF_---1RA_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_0RG1RD_0LB0RD_0LA0RF_---1LA_0LD0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5826_08 : ~halts (TM_from_str "1RB0LB_1RC0LE_1RD0RG_1LB1RG_1RA0LF_0RG1LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RE_1LD0LG_1RB1LG_1LA0RF_0LG1RA_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5826_09 : ~halts (TM_from_str "1RB0LB_1RC0RE_1LD1LF_0LD1RA_0RC0RE_1LG1LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LE_1RD1RF_0RD1LA_0LC0LE_1RG1RE_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5826_10 : ~halts (TM_from_str "1RB0LC_0RC0RA_1LD1LE_1RA0LG_0RB0LF_1LA---_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LA_1RD1RE_1LA0RG_0LB0RF_1RA---_0RE0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5826_11 : ~halts (TM_from_str "1RB0LC_0RC1LA_1LD0LB_1LE---_1LF0RE_1RG0RE_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RA_1RD0RB_1RE---_1RF0LE_1LG0LE_1RC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5826_12 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0LE_1LE0LG_1LF1LA_0RB0RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1RD0RE_1RE0RG_1RF1RA_0LB0LF_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5826_13 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RC1LD_1RB0LF_1RD1RF_1RB1LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_0LC1RD_1LB0RF_1LD1LF_1LB1RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5826_14 : ~halts (TM_from_str "1RB0LC_1LA0RF_0LD0LB_0RE1LC_0RB---_1RB0RG_0LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_0RD0RB_0LE1RC_0LB---_1LB0LG_0RE1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5826_15 : ~halts (TM_from_str "1RB0LC_1LA1RA_1RD0LA_0RE0RF_0LB1LF_1RG---_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LA_1LD0RA_0LE0LF_0RB1RF_1LG---_0LD0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5826_16 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB0LF_0LD0RE_0LF0RG_1RG1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RB0RF_0RD0LE_0RF0LG_1LG1RC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5826_17 : ~halts (TM_from_str "1RB0LC_1LB1RA_0RA1LD_0LE1LG_0LF---_1RG0RC_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1LA_0LA1RD_0RE1RG_0RF---_1LG0LC_0LF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5826_18 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LG0LD_0LE0RD_1LF---_0RB1LA_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RG0RD_0RE0LD_1RF---_0LB1RA_1RF0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5826_19 : ~halts (TM_from_str "1RB0LC_1LC0RG_1LE1LD_0LB1LA_0RF---_1LC1RF_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_1RE1RD_0RB1RA_0LF---_1RC1LF_1RE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5826_20 : ~halts (TM_from_str "1RB0LC_1LC1RA_0RD1LD_1LE1LG_0LF---_1RG0RG_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LA_0LD1RD_1RE1RG_0RF---_1LG0LG_0LF1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5826_21 : ~halts (TM_from_str "1RB0LC_1LC1RB_0RA1LD_1LE1LA_1RF1LG_1RA0RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_0LA1RD_1RE1RA_1LF1RG_1LA0LF_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5826_22 : ~halts (TM_from_str "1RB0LC_1LC1RB_0RG1LD_1LE1LA_0LF1LC_1LG---_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_0LG1RD_1RE1RA_0RF1RC_1RG---_1LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5826_23 : ~halts (TM_from_str "1RB0LC_1RC0RC_1LD0RF_0RB1LE_1LG1LF_0LD0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LC_1RD0LF_0LB1RE_1RG1RF_0RD0RA_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5826_24 : ~halts (TM_from_str "1RB0LC_1RC1RA_0RD1LC_1LD1LE_0RB1LF_1RB0LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LA_0LD1RC_1RD1RE_0LB1RF_1LB0RG_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
