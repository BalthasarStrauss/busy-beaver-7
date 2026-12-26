(* CTL7D_1627.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1627) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1627_00 : ~halts (TM_from_str "1RB0LB_1RC---_1LD0LG_0LE0LD_1RF0RC_1RE0RA_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC---_1RD0RG_0RE0RD_1LF0LC_1LE0LA_1LE1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1627_01 : ~halts (TM_from_str "1RB0LB_1RC0LD_1RD0RA_1LE1LB_1RF0LA_1RG1RF_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RD_1LD0LA_1RE1RB_1LF0RA_1LG1LF_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1627_02 : ~halts (TM_from_str "1RB0LB_1RC0LD_1RD1RE_1LE0RG_1RD0LF_1RA0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RD_1LD1LE_1RE0LG_1LD0RF_1LA0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1627_03 : ~halts (TM_from_str "1RB0LB_1RC0LF_1LD0RB_0LB1RE_---1RD_1RA1LG_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RF_1RD0LB_0RB1LE_---1LD_1LA1RG_1RF1RB") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1627_04 : ~halts (TM_from_str "1RB0LB_1RC0LG_1LD0LF_0LA1LE_1LG1LD_---0RA_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_1RD0RF_0RA1RE_1RG1RD_---0LA_0RC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1627_05 : ~halts (TM_from_str "1RB0LB_1RC0RE_1LC0LD_1LA1LD_0RG1RF_0LG0RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LE_1RC0RD_1RA1RD_0LG1LF_0RG0LA_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1627_06 : ~halts (TM_from_str "1RB0LB_1RC1LE_1LD0LF_1RB1LD_0LG0LA_---0RA_0RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RE_1RD0RF_1LB1RD_0RG0RA_---0LA_0LG0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1627_07 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD---_1LA0LD_1LF1RF_1RG1RD_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD---_1RA0RD_1RF1LF_1LG1LD_0LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1627_08 : ~halts (TM_from_str "1RB0LB_1RC1LF_1LD0RF_1LA1LE_0LA1LE_0RG0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_1RD0LF_1RA1RE_0RA1RE_0LG0LE_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1627_09 : ~halts (TM_from_str "1RB0LC_0LC1LC_1LD0RB_1RE1LA_---1RF_0RG1RE_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1RC_1RD0LB_1LE1RA_---1LF_0LG1LE_1LC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1627_10 : ~halts (TM_from_str "1RB0LC_0LC1RC_1LE1RD_0RC0RE_1RB0LF_0LG0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LC_1RE1LD_0LC0LE_1LB0RF_0RG0RA_---1RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1627_11 : ~halts (TM_from_str "1RB0LC_0LC1RD_1LA1LC_0RB1RE_1LA1RF_0RG1RD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LD_1RA1RC_0LB1LE_1RA1LF_0LG1LD_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1627_12 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD0RF_1RB0LA_1LC1RB_0RG0LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD0LF_1LB0RA_1RC1LB_0LG0RA_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1627_13 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1LF_1LA0RF_0RE1RA_0LD1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD1RF_1RA0LF_0LE1LA_0RD1LG_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1627_14 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1LF_1LA0RG_0RE1RA_0LD---_0RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD1RF_1RA0LG_0LE1LA_0RD---_0LC0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1627_15 : ~halts (TM_from_str "1RB0LC_0RC1LF_1LD1LE_0LE1LC_0RA0LB_1RA1RG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RF_1RD1RE_0RE1RC_0LA0RB_1LA1LG_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1627_16 : ~halts (TM_from_str "1RB0LC_0RC1RC_1LA1RD_1LE1RF_1LF0LD_0RB1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LC_1RA1LD_1RE1LF_1RF0RD_0LB1RG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1627_17 : ~halts (TM_from_str "1RB0LC_0RC1RE_1RD1LF_1RE0RD_1LA0LC_1LF1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_1LD1RF_1LE0LD_1RA0RC_1RF1RG_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1627_18 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LC1RD_1RA0LE_1RB0LD_0RE1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LF_1RC1LD_1LA0RE_1LB0RD_0LE1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1627_19 : ~halts (TM_from_str "1RB0LC_0RC1RF_1RD1RB_1LE1RE_1RA0LF_0LE0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LF_1LD1LB_1RE1LE_1LA0RF_0RE0LG_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1627_20 : ~halts (TM_from_str "1RB0LC_0RC1RG_1LD1RF_1RE1LG_1RF1LE_---0LD_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LG_1RD1LF_1LE1RG_1LF1RE_---0RD_1LB0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1627_21 : ~halts (TM_from_str "1RB0LC_1LA0LE_0LD1RD_0RB0RD_1LE1LF_1LG---_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RE_0RD1LD_0LB0LD_1RE1RF_1RG---_0LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1627_22 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LD_1RE0LG_1LF0LB_1RD1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD0RD_1LE0RG_1RF0RB_1LD1RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1627_23 : ~halts (TM_from_str "1RB0LC_1LA0RF_1RD0LD_1RE1LA_1LG1LB_---1RD_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LF_1LD0RD_1LE1RA_1RG1RB_---1LD_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1627_24 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB1LE_0LG1RC_1LC1RF_1RB0RE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB1RE_0RG1LC_1RC1LF_1LB0LE_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
