(* CTL7D_4175.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4175) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4175_00 : ~halts (TM_from_str "1RB1LA_0RC1RB_0LD1RF_0LE---_0LA1LE_1RG0LE_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_0RD1LF_0RE---_0RA1RE_1LG0RE_1RA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4175_01 : ~halts (TM_from_str "1RB1LA_0RC1RB_1RD0LF_1LE1RG_1LF1LE_0LA1LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1LD0RF_1RE1LG_1RF1RE_0RA1RF_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4175_02 : ~halts (TM_from_str "1RB1LA_0RC1RC_1LD1RF_1RD0LE_0LA1LE_0RG1RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LC_1RD1LF_1LD0RE_0RA1RE_0LG1LC_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4175_03 : ~halts (TM_from_str "1RB1LA_1LA1RC_1RB1RD_0LE0LG_1LA1LF_---0RB_0LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1LC_1LB1LD_0RE0RG_1RA1RF_---0LB_0RA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4175_04 : ~halts (TM_from_str "1RB1LA_1LC0LG_---0LD_1RE0LE_0RF1LC_1LG1RE_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0RG_---0RD_1LE0RE_0LF1RC_1RG1LE_1LA1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4175_05 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RE0LD_1LE0LF_1RA0LA_1LG1LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0LE0RD_1RE0RF_1LA0RA_1RG1RE_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4175_06 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RD1RD_1LE1LD_1LA0LF_1LA0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LD1LD_1RE1RD_1RA0RF_1RA0RG_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4175_07 : ~halts (TM_from_str "1RB1LA_1LC0RG_0LD0LC_0LE0RB_1RE1LF_---1RD_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LG_0RD0RC_0RE0LB_1LE1RF_---1LD_1RD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4175_08 : ~halts (TM_from_str "1RB1LA_1LC1LD_1LA1RB_1LC1RE_0RD1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RD_1RA1LB_1RC1LE_0LD1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4175_09 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LA0LD_1RE0LE_0RB1LG_0RF1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RF_1RA0RD_1LE0RE_0LB1RG_0LF1LE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4175_10 : ~halts (TM_from_str "1RB1LA_1LC1LF_1LG1LD_1RE0RG_---0RA_1RB1RF_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RF_1RG1RD_1LE0LG_---0LA_1LB1LF_1LD0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4175_11 : ~halts (TM_from_str "1RB1LA_1LC1LG_0LA1RD_1RA0RE_1LF0RC_1LG---_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RG_0RA1LD_1LA0LE_1RF0LC_1RG---_0RB1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4175_12 : ~halts (TM_from_str "1RB1LA_1LC1RE_0LA1RD_---0RB_1RF0LG_0RC1LC_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_0RA1LD_---0LB_1LF0RG_0LC1RC_1LE0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4175_13 : ~halts (TM_from_str "1RB1LA_1LC1RF_---0LD_1LE0LE_0RA1LB_0RG0LC_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LF_---0RD_1RE0RE_0LA1RB_0LG0RC_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4175_14 : ~halts (TM_from_str "1RB1LA_1RC0LB_1LD0RD_1RE1LB_1RF0RC_1RB1RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RB_1RD0LD_1LE1RB_1LF0LC_1LB1LG_---1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_4175_15 : ~halts (TM_from_str "1RB1LA_1RC0LD_0LA0RC_1LF0LE_1RD1LD_1LG1LB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_0RA0LC_1RF0RE_1LD1RD_1RG1RB_1RB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4175_16 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD0RA_1RB0LA_1RF1LF_1RG0LD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD0LA_1LB0RA_1LF1RF_1LG0RD_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4175_17 : ~halts (TM_from_str "1RB1LA_1RC1LB_1RD1RF_1LE1LF_1LA0LE_1RG0RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RB_1LD1LF_1RE1RF_1RA0RE_1LG0LB_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4175_18 : ~halts (TM_from_str "1RB1LA_1RC1LC_0LA0RD_1RF0LE_1LD0LA_1RG0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RC_0RA0LD_1LF0RE_1RD0RA_1LG0LA_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4175_19 : ~halts (TM_from_str "1RB1LA_1RC1RD_0RD1RG_1LE0RE_0LF0LE_0RA0LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LD_0LD1LG_1RE0LE_0RF0RE_0LA0RA_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4175_20 : ~halts (TM_from_str "1RB1LB_0LC0LD_1LD1RC_1RF1LE_1RC0LA_1RG0RD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RD_1RD1LC_1LF1RE_1LC0RA_1LG0LD_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4175_21 : ~halts (TM_from_str "1RB1LB_0LC0LE_---1LD_1RA0RE_1RF0LF_1RG1LB_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RE_---1RD_1LA0LE_1LF0RF_1LG1RB_1RC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4175_22 : ~halts (TM_from_str "1RB1LB_1LA0RC_1LF0RD_0LG0LE_0RB---_1LG0LD_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0LC_1RF0LD_0RG0RE_0LB---_1RG0RD_0LA0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4175_23 : ~halts (TM_from_str "1RB1LB_1LC0RC_1RG0LD_1RE1LD_0RF1LC_1RA0LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LC_1LG0RD_1LE1RD_0LF1RC_1LA0RF_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4175_24 : ~halts (TM_from_str "1RB1LB_1LC0RD_1LD0RB_1RE0LC_1LA1RF_0RA1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LD_1RD0LB_1LE0RC_1RA1LF_0LA1LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
