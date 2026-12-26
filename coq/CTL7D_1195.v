(* CTL7D_1195.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1195) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1195_00 : ~halts (TM_from_str "1RB1LF_1LC0LF_1RE1LD_0LC0LG_0RF0RA_1LC0RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RF_1LE1RD_0RC0RG_0LF0LA_1RC0LD_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1195_01 : ~halts (TM_from_str "1RB1LF_1LC0LG_---1LD_1RE1LB_1LA0LF_1RD0RG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RG_---1RD_1LE1RB_1RA0RF_1LD0LG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1195_02 : ~halts (TM_from_str "1RB1LF_1LC0LG_0LD0LC_0RE1LF_1RE0RA_0RC0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RG_0RD0RC_0LE1RF_1LE0LA_0LC0RB_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1195_03 : ~halts (TM_from_str "1RB1LF_1LC0LG_0LD0LC_0RE1LF_1RE0RA_0RC0LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RG_0RD0RC_0LE1RF_1LE0LA_0LC0RB_---1RD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1195_04 : ~halts (TM_from_str "1RB1LF_1LC0LG_1LE1LD_1LC1LG_1RA0LA_---0LE_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RG_1RE1RD_1RC1RG_1LA0RA_---0RE_0RE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1195_05 : ~halts (TM_from_str "1RB1LF_1LC0LG_1LE1LD_1LC1LG_1RA0LA_---0LE_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RG_1RE1RD_1RC1RG_1LA0RA_---0RE_1LA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1195_06 : ~halts (TM_from_str "1RB1LF_1LC0LG_1RG1RD_0RB0LE_1RF0LE_1LB---_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RG_1LG1LD_0LB0RE_1LF0RE_1RB---_1RA0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1195_07 : ~halts (TM_from_str "1RB1LF_1LC0RA_---1LD_1RE1LB_1LA0LF_0LG0RG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_---1RD_1LE1RB_1RA0RF_0RG0LG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1195_08 : ~halts (TM_from_str "1RB1LF_1LC0RA_0LD0LC_1LE1RA_1RF0LG_0RD0RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_0RD0RC_1RE1LA_1LF0RG_0LD0LD_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1195_09 : ~halts (TM_from_str "1RB1LF_1LC0RA_0LD0LC_1LE1RA_1RF0LG_1RA0RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_0RD0RC_1RE1LA_1LF0RG_1LA0LD_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1195_10 : ~halts (TM_from_str "1RB1LF_1LC0RA_0LE0LD_1LE---_1LA1LG_0RF0RC_0LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_0RE0RD_1RE---_1RA1RG_0LF0LC_0RF1RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1195_11 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RD0RD_1LA1RE_1LA1RC_0LG---_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_0LD0LD_1RA1LE_1RA1LC_0RG---_0RE1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1195_12 : ~halts (TM_from_str "1RB1LF_1LC0RA_0RE0LD_0LC1LA_1RF0RG_1RC1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_0LE0RD_0RC1RA_1LF0LG_1LC1RG_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1195_13 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LE0LD_1LE0LG_0RB1LC_1RG---_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_1RE0RD_1RE0RG_0LB1RC_1LG---_1RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1195_14 : ~halts (TM_from_str "1RB1LF_1LC0RA_1LE0RD_1LA1RE_1LA1RC_0LG---_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_1RE0LD_1RA1LE_1RA1LC_0RG---_0RE1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1195_15 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RD1LB_1LF1RE_0RA1RD_0LG0LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_1LD1RB_1RF1LE_0LA1LD_0RG0RE_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1195_16 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RD1LC_1LF1LE_0LG0LC_1RG1LD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_1LD1RC_1RF1RE_0RG0RC_1LG1RD_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1195_17 : ~halts (TM_from_str "1RB1LF_1LC0RA_1RE0LD_0RB0LA_---1RA_0LE0LG_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LA_1LE0RD_0LB0RA_---1LA_0RE0RG_0LD0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1195_18 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LE1LD_1LA---_0RA1LE_0LG1RE_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LB_0RE1RD_1RA---_0LA1RE_0RG1LE_0RE0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1195_19 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LE1LD_1LA---_0RA1LF_0LG1LE_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LB_0RE1RD_1RA---_0LA1RF_0RG1RE_0RE0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1195_20 : ~halts (TM_from_str "1RB1LF_1LC0RB_0LF1LD_1LE0RD_1LA---_0LC1RG_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LB_0RF1RD_1RE0LD_1RA---_0RC1LG_1LC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1195_21 : ~halts (TM_from_str "1RB1LF_1LC0RB_1RC0LD_1LE0RA_0LC0LF_1LD1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LB_1LC0RD_1RE0LA_0RC0RF_1RD1RG_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1195_22 : ~halts (TM_from_str "1RB1LF_1LC0RC_---1RD_1LE1RD_1RD1LA_1RG0LE_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_---1LD_1RE1LD_1LD1RA_1LG0RE_0RF0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1195_23 : ~halts (TM_from_str "1RB1LF_1LC0RC_1LD0LC_1RD0RE_1LA1RE_1LG0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_1RD0RC_1LD0LE_1RA1LE_1RG0RA_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1195_24 : ~halts (TM_from_str "1RB1LF_1LC0RC_1LF0RD_1RE1LD_---1RC_1RD0LG_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LC_1RF0LD_1LE1RD_---1LC_1LD0RG_1LA1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
