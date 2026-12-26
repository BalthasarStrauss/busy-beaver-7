(* CTL7D_1193.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1193) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1193_00 : ~halts (TM_from_str "1RB1LF_1LC0LA_1LD1RD_0LG1RE_1LA1RC_---0LB_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_1RD1LD_0RG1LE_1RA1LC_---0RB_1LB0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1193_01 : ~halts (TM_from_str "1RB1LF_1LC0LA_1RB1RD_0RB0RE_1LA1RF_1RG1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_1LB1LD_0LB0LE_1RA1LF_1LG1RA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1193_02 : ~halts (TM_from_str "1RB1LF_1LC0LA_1RB1RD_1LA0RE_1LC1RF_1RG1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_1LB1LD_1RA0LE_1RC1LF_1LG1RA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1193_03 : ~halts (TM_from_str "1RB1LF_1LC0LA_1RB1RD_1LE0RE_1LA1RF_1RG1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_1LB1LD_1RE0LE_1RA1LF_1LG1RA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1193_04 : ~halts (TM_from_str "1RB1LF_1LC0LA_1RB1RD_1LE0RE_1LC1RF_1RG1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_1LB1LD_1RE0LE_1RC1LF_1LG1RA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1193_05 : ~halts (TM_from_str "1RB1LF_1LC0LA_1RB1RD_1RA0RE_1LC1RF_1RG1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_1LB1LD_1LA0LE_1RC1LF_1LG1RA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1193_06 : ~halts (TM_from_str "1RB1LF_1LC0LA_1RD1LC_1LE0RC_1LF1LE_0LG0LB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_1LD1RC_1RE0LC_1RF1RE_0RG0RB_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1193_07 : ~halts (TM_from_str "1RB1LF_1LC0LA_1RD1LC_1LE0RC_1LF1LE_1LG0LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_1LD1RC_1RE0LC_1RF1RE_1RG0RB_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1193_08 : ~halts (TM_from_str "1RB1LF_1LC0LA_1RD1LC_1RE1LE_1RF0LE_1RA0RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_1LD1RC_1LE1RE_1LF0RE_1LA0LG_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1193_09 : ~halts (TM_from_str "1RB1LF_1LC0LA_1RD1LD_1RE1LD_1LA0RD_1LG0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_1LD1RD_1LE1RD_1RA0LD_1RG0RB_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1193_10 : ~halts (TM_from_str "1RB1LF_1LC0LA_1RD1RD_1RE1LD_1LA0RD_1LG0LB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_1LD1LD_1LE1RD_1RA0LD_1RG0RB_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1193_11 : ~halts (TM_from_str "1RB1LF_1LC0LA_1RD1RD_1RE1LD_1LA0RD_1LG0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_1LD1LD_1LE1RD_1RA0LD_1RG0RB_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1193_12 : ~halts (TM_from_str "1RB1LF_1LC0LA_1RE0LD_1LB1RD_0RG1LD_0LC1LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_1LE0RD_1RB1LD_0LG1RD_0RC1RA_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1193_13 : ~halts (TM_from_str "1RB1LF_1LC0LA_1RE0LD_1LB1RD_0RG1RD_0LC1LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RA_1LE0RD_1RB1LD_0LG1LD_0RC1RA_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1193_14 : ~halts (TM_from_str "1RB1LF_1LC0LB_1RA0LD_1LE0LG_0RB1RA_1RE1RF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RB_1LA0RD_1RE0RG_0LB1LA_1LE1LF_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1193_15 : ~halts (TM_from_str "1RB1LF_1LC0LB_1RE1RD_0LE1LB_0LA0RC_1LG---_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RB_1LE1LD_0RE1RB_0RA0LC_1RG---_1RC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1193_16 : ~halts (TM_from_str "1RB1LF_1LC0LC_1RD0LC_1RE0RG_0RA1LF_0LB0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RC_1LD0RC_1LE0LG_0LA1RF_0RB0RE_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1193_17 : ~halts (TM_from_str "1RB1LF_1LC0LC_1RF1LD_0RE1RD_0RB1RA_0LG1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RC_1LF1RD_0LE1LD_0LB1LA_0RG1RA_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1193_18 : ~halts (TM_from_str "1RB1LF_1LC0LD_0LE1LD_1LB1RF_0RA1LE_0RG0RD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RD_0RE1RD_1RB1LF_0LA1RE_0LG0LD_---0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1193_19 : ~halts (TM_from_str "1RB1LF_1LC0LD_1RE1LD_1LC0LC_0RC0LA_1RG1RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RD_1LE1RD_1RC0RC_0LC0RA_1LG1LB_---0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1193_20 : ~halts (TM_from_str "1RB1LF_1LC0LE_0LD1LC_1RA0LA_---0RD_0LG0LD_0RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_0RD1RC_1LA0RA_---0LD_0RG0RD_0LG0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1193_21 : ~halts (TM_from_str "1RB1LF_1LC0LE_0LD1LC_1RA0LA_0LB0RD_0LG0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_0RD1RC_1LA0RA_0RB0LD_0RG0RD_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1193_22 : ~halts (TM_from_str "1RB1LF_1LC0LE_0LG0LD_1RE1LC_1RA0LF_---0RC_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_0RG0RD_1LE1RC_1LA0RF_---0LC_0LE0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1193_23 : ~halts (TM_from_str "1RB1LF_1LC0LE_0RD0LC_1LA1RD_---1RC_1LE1LG_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_0LD0RC_1RA1LD_---1LC_1RE1RG_0RA0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1193_24 : ~halts (TM_from_str "1RB1LF_1LC0LE_1LA0RD_0RE1RE_1RF1RD_1LG0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_1RA0LD_0LE1LE_1LF1LD_1RG0LB_---0RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
