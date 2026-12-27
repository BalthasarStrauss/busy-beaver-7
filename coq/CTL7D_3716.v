(* CTL7D_3716.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3716) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3716_00 : ~halts (TM_from_str "1RB1LE_0RC---_1RD1LG_1RE0RF_0LF1RG_0LA0LC_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC---_1LD1RG_1LE0LF_0RF1LG_0RA0RC_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3716_01 : ~halts (TM_from_str "1RB1LE_0RC0LB_1LD0RA_0LA0LD_0RF0LF_---1LG_0LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RB_1RD0LA_0RA0RD_0LF0RF_---1RG_0RC1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3716_02 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD1RA_0LA---_1LF0LG_0RC0LE_1LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD1LA_0RA---_1RF0RG_0LC0RE_1RF1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3716_03 : ~halts (TM_from_str "1RB1LE_0RC0RF_1LD0LF_1LA---_0LA1RC_0RA0LG_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1RD0RF_1RA---_0RA1LC_0LA0RG_0LE0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3716_04 : ~halts (TM_from_str "1RB1LE_0RC0RF_1RD1RC_1LE1LD_1LA0LA_1RG0RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LF_1LD1LC_1RE1RD_1RA0RA_1LG0LA_---0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3716_05 : ~halts (TM_from_str "1RB1LE_0RC0RG_1RD---_1LE0RA_1LA0LF_0LE0LB_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1LD---_1RE0LA_1RA0RF_0RE0RB_0LC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3716_06 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LA1RB_0LF0LA_0LB1LD_---1LG_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RD_1RA1LB_0RF0RA_0RB1RD_---1RG_1LE1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3716_07 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0LD_0RE1LG_1LA1RD_1RA1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0RD_0LE1RG_1RA1LD_1LA1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3716_08 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD1RB_0LA1LB_1RF0LE_0RD1RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD1LB_0RA1RB_1LF0RE_0LD1LE_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3716_09 : ~halts (TM_from_str "1RB1LE_1LB0RC_1RD1LC_1LA0RC_1LF0LG_---0LG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RB0LC_1LD1RC_1RA0LC_1RF0RG_---0RG_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3716_10 : ~halts (TM_from_str "1RB1LE_1LC0LF_1RG1LD_1RE1LB_---0RF_0LD1RG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RF_1LG1RD_1LE1RB_---0LF_0RD1LG_0RG1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3716_11 : ~halts (TM_from_str "1RB1LE_1LC0RA_1LA1LD_0LC0LF_0LD0LG_0RC0RE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LA_1RA1RD_0RC0RF_0RD0RG_0LC0LE_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3716_12 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LA0LC_1LA1RD_0RF1LF_1LG0LA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RA0RC_1RA1LD_0LF1RF_1RG0RA_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3716_13 : ~halts (TM_from_str "1RB1LE_1LC0RE_0LD1LC_1LA0RF_1LF0LG_0RG---_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_0RD1RC_1RA0LF_1RF0RG_0LG---_1LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3716_14 : ~halts (TM_from_str "1RB1LE_1LC0RF_0LD1RC_1LG0RE_1LA0LF_1LE1LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LF_0RD1LC_1RG0LE_1RA0RF_1RE1RD_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3716_15 : ~halts (TM_from_str "1RB1LE_1LC0RG_1LE0LD_0LB1LE_0LF0LG_1RA---_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_1RE0RD_0RB1RE_0RF0RG_1LA---_1RC0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3716_16 : ~halts (TM_from_str "1RB1LE_1LC0RG_1RD1LC_1LA0RC_1LF0LG_---1RA_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LG_1LD1RC_1RA0LC_1RF0RG_---1LA_1RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3716_17 : ~halts (TM_from_str "1RB1LE_1LC1LA_1RE0LD_1LB0RF_0LG1RC_0RC---_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RA_1LE0RD_1RB0LF_0RG1LC_0LC---_1RD1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3716_18 : ~halts (TM_from_str "1RB1LE_1LC1RA_0LD1LB_1RA0LB_1LG0RF_0RA1RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LA_0RD1RB_1LA0RB_1RG0LF_0LA1LE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3716_19 : ~halts (TM_from_str "1RB1LE_1LC1RD_0LG1LA_0RF1RA_1RD0LC_---1RA_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LD_0RG1RA_0LF1LA_1LD0RC_---1LA_1LB0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3716_20 : ~halts (TM_from_str "1RB1LE_1RC---_1LD1RA_0LE0LD_1RF1LC_0RE1LG_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC---_1RD1LA_0RE0RD_1LF1RC_0LE1RG_0LC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3716_21 : ~halts (TM_from_str "1RB1LE_1RC0LC_1LD0LG_1LE1LD_1RF0LC_---0RA_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RC_1RD0RG_1RE1RD_1LF0RC_---0LA_0LA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3716_22 : ~halts (TM_from_str "1RB1LE_1RC0LF_0RD0LA_0LE0RC_1LF1LG_1LC0LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RF_0LD0RA_0RE0LC_1RF1RG_1RC0RB_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3716_23 : ~halts (TM_from_str "1RB1LE_1RC0LF_1RD0LG_1LE0RC_0LB1LA_---0LA_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RF_1LD0RG_1RE0LC_0RB1RA_---0RA_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3716_24 : ~halts (TM_from_str "1RB1LE_1RC0RA_1RD0RG_1LA---_1RF0LA_0RC1RG_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0LA_1LD0LG_1RA---_1LF0RA_0LC1LG_1RA0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
