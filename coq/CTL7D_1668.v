(* CTL7D_1668.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1668) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1668_00 : ~halts (TM_from_str "1RB1RD_1LC0RA_---1LA_1RA0LE_1LF1LE_1RB0LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LA_---1RA_1LA0RE_1RF1RE_1LB0RG_1RF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1668_01 : ~halts (TM_from_str "1RB1RD_1LC0RC_0RG1RA_1LE1LB_1LF1LF_0LA0LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LC_0LG1LA_1RE1RB_1RF1RF_0RA0RE_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1668_02 : ~halts (TM_from_str "1RB1RD_1LC0RE_1LD1LC_1RA0LB_1RF1LD_1RG0RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_1RD1RC_1LA0RB_1LF1RD_1LG0LD_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1668_03 : ~halts (TM_from_str "1RB1RD_1LC0RF_0RA1LD_0RE1RE_0RC0LF_1LB1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_0LA1RD_0LE1LE_0LC0RF_1RB1RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1668_04 : ~halts (TM_from_str "1RB1RD_1LC1LB_0RA0LC_---0RE_1RF1RE_0LG0LB_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_0LA0RC_---0LE_1LF1LE_0RG0RB_1LC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1668_05 : ~halts (TM_from_str "1RB1RD_1LC1LB_0RA0LC_1RC0RE_---1RF_1RG1RE_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_0LA0RC_1LC0LE_---1LF_1LG1LE_0RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1668_06 : ~halts (TM_from_str "1RB1RD_1LC1LB_1LD0LB_0RE1LF_1RF0RA_1RG0RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1RD0RB_0LE1RF_1LF0LA_1LG0LC_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1668_07 : ~halts (TM_from_str "1RB1RD_1LC1LB_1RA0LB_0RA1RE_0LF1RF_0RG1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RB_1LA0RB_0LA1LE_0RF1LF_0LG1LD_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1668_08 : ~halts (TM_from_str "1RB1RD_1LC1RD_---1RB_0RE1RC_1LE1LF_0RA0LG_1LF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LD_---1LB_0LE1LC_1RE1RF_0LA0RG_1RF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1668_09 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LD0LB_1RE0LC_1RA0RD_0RG---_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_1RD0RB_1LE0RC_1LA0LD_0LG---_1LC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1668_10 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LE1LD_1LE0RA_1LA0LC_0RG1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_1RE1RD_1RE0LA_1RA0RC_0LG1LA_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1668_11 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LF0RA_1LE0RC_1RB0LF_1LG---_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_1RF0LA_1RE0LC_1LB0RF_1RG---_0RE0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1668_12 : ~halts (TM_from_str "1RB1RD_1RC---_1LD1RA_1LE0LD_1LF1RG_1RC0LF_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_1RD1LA_1RE0RD_1RF1LG_1LC0RF_0LC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1668_13 : ~halts (TM_from_str "1RB1RD_1RC0LA_0RD1RB_0LE0RC_1LF1LE_0LB1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RA_0LD1LB_0RE0LC_1RF1RE_0RB1RG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1668_14 : ~halts (TM_from_str "1RB1RD_1RC0RA_1LD1RB_1LF0LE_---0LC_0LA0LG_0LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LA_1RD1LB_1RF0RE_---0RC_0RA0RG_0RF1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1668_15 : ~halts (TM_from_str "1RB1RD_1RC0RB_1LA1RA_1LC1LE_0LF0LD_1LB0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LB_1RA1LA_1RC1RE_0RF0RD_1RB0RG_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1668_16 : ~halts (TM_from_str "1RB1RD_1RC0RC_1LD0RA_0LG0LE_---0LF_1LA1LC_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LC_1RD0LA_0RG0RE_---0RF_1RA1RC_1RF0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1668_17 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LA0LF_---1LE_1LC0LE_1RG0RA_1RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LF_1RA0RF_---1RE_1RC0RE_1LG0LA_1LG1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1668_18 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD---_1LE0LD_1RA0LF_1RA1LG_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD---_1RE0RD_1LA0RF_1LA1RG_1RA1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1668_19 : ~halts (TM_from_str "1RB1RD_1RC1LG_0LD1LB_1RE1LD_0RF0LA_1LC1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RG_0RD1RB_1LE1RD_0LF0RA_1RC1LF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1668_20 : ~halts (TM_from_str "1RB1RD_1RC1LG_1LA0RG_1RE0LE_0RC1LF_---0LD_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1RG_1RA0LG_1LE0RE_0LC1RF_---0RD_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1668_21 : ~halts (TM_from_str "1RB1RD_1RC1RE_1LD0LG_1RA0LE_0RC0LF_1LB1LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LE_1RD0RG_1LA0RE_0LC0RF_1RB1RD_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1668_22 : ~halts (TM_from_str "1RB1RE_0LB0RC_1LD---_1RA1RA_1LF0RD_1RG0LG_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB0LC_1RD---_1LA1LA_1RF0LD_1LG0RG_0LC0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1668_23 : ~halts (TM_from_str "1RB1RE_0LB1LC_1LD0LD_1RE1LC_1RG0RF_1LA1RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RB1RC_1RD0RD_1LE1RC_1LG0LF_1RA1LA_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1668_24 : ~halts (TM_from_str "1RB1RE_0LC0LG_---1LD_1LE1LD_0RF1LB_0RA1RF_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC0RG_---1RD_1RE1RD_0LF1RB_0LA1LF_0RD1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
