(* CTL7D_5961.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5961) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5961_00 : ~halts (TM_from_str "1RB---_0LC0RD_0RA1RD_1LC1RE_1LF0RE_1LG1LB_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LD_0LA1LD_1RC1LE_1RF0LE_1RG1RB_0RF1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5961_01 : ~halts (TM_from_str "1RB---_0LC1RD_0LB1LA_0RE1RE_1LC1RF_1LF0LG_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LD_0RB1RA_0LE1LE_1RC1LF_1RF0RG_1RG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5961_02 : ~halts (TM_from_str "1RB---_0RC0LC_1RD1LG_0RE0LC_1LD1RF_1RE1RA_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_1LD1RG_0LE0RC_1RD1LF_1LE1LA_0RE0RD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5961_03 : ~halts (TM_from_str "1RB---_0RC0LF_1RD1RG_1RE0RF_1LE0LB_1LE0RC_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD1LG_1LE0LF_1RE0RB_1RE0LC_1LA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5961_04 : ~halts (TM_from_str "1RB---_0RC0RD_1LD0RG_1LE0LG_0RB0LF_0LD1LA_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LD_1RD0LG_1RE0RG_0LB0RF_0RD1RA_1LB0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5961_05 : ~halts (TM_from_str "1RB---_0RC0RE_1LD---_0LD1RA_1LF0RB_1LE0RG_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD---_0RD1LA_1RF0LB_1RE0LG_1RA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5961_06 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RF_0LD0RA_1LE0LA_0RB0RG_0RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0LF_0RD0LA_1RE0RA_0LB0LG_0LF0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5961_07 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RF_0LD1RA_1LE0RC_0RG0RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LE_1RD0LF_0RD1LA_1RE0LC_0LG0LB_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5961_08 : ~halts (TM_from_str "1RB---_0RC1LC_0RD0RB_1RE0RG_1LE1LF_0LF1RA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RC_0LD0LB_1LE0LG_1RE1RF_0RF1LA_1RG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5961_09 : ~halts (TM_from_str "1RB---_0RC1RF_0RD0LD_1LE0LB_0RB0LC_1RD0RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_0LD0RD_1RE0RB_0LB0RC_1LD0LG_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5961_10 : ~halts (TM_from_str "1RB---_1LC0LD_0LA0RB_1LE1RF_1LF0LB_0RG0RF_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RD_0RA0LB_1RE1LF_1RF0RB_0LG0LF_1RB1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5961_11 : ~halts (TM_from_str "1RB---_1LC0LF_1RD0LB_0RE1RC_1RB0RA_0RG0LG_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_1LD0RB_0LE1LC_1LB0LA_0LG0RG_0LC1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5961_12 : ~halts (TM_from_str "1RB---_1LC0RB_1LG0LD_0RE1LD_1RF1RB_1LG1RA_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LB_1RG0RD_0LE1RD_1LF1LB_1RG1LA_0RC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5961_13 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LD_0RE0LC_0LF0RA_1RA0LA_0LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1RD0RD_0LE0RC_0RF0LA_1LA0RA_0RG0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5961_14 : ~halts (TM_from_str "1RB---_1LC1LF_1LE0RD_1RC1RD_0RD1LB_0RE0LG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1RF_1RE0LD_1LC1LD_0LD1RB_0LE0RG_0RA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5961_15 : ~halts (TM_from_str "1RB---_1LC1RF_0RB0LD_1LE0RG_0LC0LB_0RD0LG_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0LB0RD_1RE0LG_0RC0RB_0LD0RG_0RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5961_16 : ~halts (TM_from_str "1RB---_1LC1RF_0RB1LD_0LE0RC_0RA0LG_1RA1RE_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0LB1RD_0RE0LC_0LA0RG_1LA1LE_0RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5961_17 : ~halts (TM_from_str "1RB---_1LC1RF_0RE0LD_0LE0LC_1RA0RG_1RB0RG_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LF_0LE0RD_0RE0RC_1LA0LG_1LB0LG_0LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5961_18 : ~halts (TM_from_str "1RB---_1LC1RG_0RE0LD_0LC0LB_1RF0RG_1RC1LG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0LE0RD_0RC0RB_1LF0LG_1LC1RG_0LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5961_19 : ~halts (TM_from_str "1RB---_1LC1RG_1RE0LD_0LC0RA_1LF1RC_1RA0LF_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_1LE0RD_0RC0LA_1RF1LC_1LA0RF_0LB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5961_20 : ~halts (TM_from_str "1RB0LA_0RC1RG_0LD1RF_1LE1RE_1RD0LA_1LC0RB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LG_0RD1LF_1RE1LE_1LD0RA_1RC0LB_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5961_21 : ~halts (TM_from_str "1RB0LA_1RC0LG_1RD1LA_1RE1RD_0LF0RC_---1LB_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RG_1LD1RA_1LE1LD_0RF0LC_---1RB_1RC0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5961_22 : ~halts (TM_from_str "1RB0LB_0LB1RC_1RD---_1RE0RF_1LA0RG_1LF0RE_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RB1LC_1LD---_1LE0LF_1RA0LG_1RF0LE_1RC0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5961_23 : ~halts (TM_from_str "1RB0LB_0RC0LD_1LA0RF_1LB1LE_1RA0LC_1RG---_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RD_1RA0LF_1RB1RE_1LA0RC_1LG---_1LE1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5961_24 : ~halts (TM_from_str "1RB0LB_1LB0RC_1RA0LD_1LE1LF_0LC0RD_1RE0LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RB0LC_1LA0RD_1RE1RF_0RC0LD_1LE0RG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
