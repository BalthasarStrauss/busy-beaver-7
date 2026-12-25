(* CTL7D_1059.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1059) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1059_00 : ~halts (TM_from_str "1RB1LD_1RC1RB_1RD1RE_1LA0LA_0RF0LA_---1LG_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LB_1LD1LE_1RA0RA_0LF0RA_---1RG_1RF0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1059_01 : ~halts (TM_from_str "1RB1LD_1RC1RC_1LA0LF_1LE1LD_1RF0LC_---0RG_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LC_1RA0RF_1RE1RD_1LF0RC_---0LG_1LB1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1059_02 : ~halts (TM_from_str "1RB1LD_1RC1RC_1LA0RF_---0LE_1LC0LG_0RE0LE_1RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LC_1RA0LF_---0RE_1RC0RG_0LE0RE_1LF1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1059_03 : ~halts (TM_from_str "1RB1LD_1RC1RC_1LA1RE_1LE0LB_1RB1LF_0LG0RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LC_1RA1LE_1RE0RB_1LB1RF_0RG0LB_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1059_04 : ~halts (TM_from_str "1RB1LD_1RC1RC_1RD0LC_1RE1RG_1LF0RA_0LC1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LC_1LD0RC_1LE1LG_1RF0LA_0RC1RF_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1059_05 : ~halts (TM_from_str "1RB1LD_1RC1RD_0LA0RF_1LG0LE_1RE1LC_---1RA_0RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LD_0RA0LF_1RG0RE_1LE1RC_---1LA_0LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1059_06 : ~halts (TM_from_str "1RB1LD_1RC1RD_1LA---_0RE0LE_1LF1RE_0LC0LG_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LD_1RA---_0LE0RE_1RF1LE_0RC0RG_0LD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1059_07 : ~halts (TM_from_str "1RB1LD_1RC1RD_1LA0RE_0LA0LB_0LA1RF_1RG0LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LD_1RA0LE_0RA0RB_0RA1LF_1LG0RC_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1059_08 : ~halts (TM_from_str "1RB1LD_1RC1RD_1LA0RE_0LA0LB_0LA1RF_1RG0LC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LD_1RA0LE_0RA0RB_0RA1LF_1LG0RC_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1059_09 : ~halts (TM_from_str "1RB1LD_1RC1RD_1LA0RE_0LA0LB_1LF1RF_1RG1RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LD_1RA0LE_0RA0RB_1RF1LF_1LG1LC_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1059_10 : ~halts (TM_from_str "1RB1LD_1RC1RD_1LA0RE_1LG1LE_0LF0RB_1RG---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LD_1RA0LE_1RG1RE_0RF0LB_1LG---_0RA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1059_11 : ~halts (TM_from_str "1RB1LD_1RC1RD_1LA0RF_0RE0LB_---1LF_0LA1RG_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LD_1RA0LF_0LE0RB_---1RF_0RA1LG_1LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1059_12 : ~halts (TM_from_str "1RB1LD_1RC1RD_1LA0RF_0RE0LB_---1LF_0LA1RG_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LD_1RA0LF_0LE0RB_---1RF_0RA1LG_1LE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1059_13 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA0RF_1LC1LA_---0LD_0RG0LD_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA0LF_1RC1RA_---0RD_0LG0RD_1LG0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1059_14 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA0RG_0LF0RB_1LF---_1LC0LB_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA0LG_0RF0LB_1RF---_1RC0RB_0LD0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1059_15 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RA_---1LE_1LC0LF_1LG0RA_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA1LA_---1RE_1RC0RF_1RG0LA_1RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1059_16 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RA_---1LE_1LC0LF_1LG0RA_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA1LA_---1RE_1RC0RF_1RG0LA_1RC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1059_17 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RA_---1LE_1LC0LF_1RG0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA1LA_---1RE_1RC0RF_1LG0LA_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1059_18 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RA_---1LE_1LF0LG_0LA1RA_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA1LA_---1RE_1RF0RG_0RA1LA_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1059_19 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RA_0LF1LE_1LD0LG_0RA---_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA1LA_0RF1RE_1RD0RG_0LA---_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1059_20 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RA_0LF1LE_1LD0LG_0RA---_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA1LA_0RF1RE_1RD0RG_0LA---_1RE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1059_21 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RA_0LG1LE_1LC0LF_1LE0RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA1LA_0RG1RE_1RC0RF_1RE0LD_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1059_22 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RA_1LE0RA_1LF0LD_0LG1LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA1LA_1RE0LA_1RF0RD_0RG1RE_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1059_23 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RA_1LE0RA_1LF0LD_0LG1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA1LA_1RE0LA_1RF0RD_0RG1LA_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1059_24 : ~halts (TM_from_str "1RB1LD_1RC1RE_0LA1RF_---1LE_1LC0LG_1RB1LD_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LE_0RA1LF_---1RE_1RC0RG_1LB1RD_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
