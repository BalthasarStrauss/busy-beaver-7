(* CTL7D_800.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 800) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_800_00 : ~halts (TM_from_str "1RB0RG_1LC1LG_---0LD_1RE0LE_1RF1LC_1LB0LA_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RG_---0RD_1LE0RE_1LF1RC_1RB0RA_1LE0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_800_01 : ~halts (TM_from_str "1RB0RG_1LC1LG_0RD1LB_0LF1RE_---0RF_1RA1RF_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RG_0LD1RB_0RF1LE_---0LF_1LA1LF_0LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_800_02 : ~halts (TM_from_str "1RB0RG_1LC1LG_1LE1RD_---0LE_1RF1RE_1LB0RA_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RG_1RE1LD_---0RE_1LF1LE_1RB0LA_1LD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_800_03 : ~halts (TM_from_str "1RB0RG_1LC1LG_1RD0LB_0LF0RE_1RD1RA_---0LA_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RG_1LD0RB_0RF0LE_1LD1LA_---0RA_1RB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_800_04 : ~halts (TM_from_str "1RB0RG_1LC1LG_1RD0LB_0LF0RE_1RD1RA_---0LE_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RG_1LD0RB_0RF0LE_1LD1LA_---0RE_1RB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_800_05 : ~halts (TM_from_str "1RB0RG_1LC1LG_1RD1LB_1RA1RE_1RD0RF_---1RD_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RG_1LD1RB_1LA1LE_1LD0LF_---1LD_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_800_06 : ~halts (TM_from_str "1RB0RG_1LC1RA_---1LD_1LE0LF_1LF0RB_1RB0LB_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_---1RD_1RE0RF_1RF0LB_1LB0RB_1LA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_800_07 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0LC_1RD0RE_0RF1LF_1LA---_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0RD0RC_1LD0LE_0LF1RF_1RA---_1RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_800_08 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0LC_1RD0RE_0RF1LG_1RG---_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0RD0RC_1LD0LE_0LF1RG_1LG---_1RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_800_09 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0LC_1RD0RE_1RF1LG_0RG---_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0RD0RC_1LD0LE_1LF1RG_0LG---_1RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_800_10 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD0LC_1RD0RE_1RF1LG_1LB---_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0RD0RC_1LD0LE_1LF1RG_1RB---_1RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_800_11 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LD1LD_0LE0LC_0RF1RB_1RE---_0RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0RD1RD_0RE0RC_0LF1LB_1LE---_0LC1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_800_12 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LE1LD_0LC0RG_1RF0LB_0RA---_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0RE1RD_0RC0LG_1LF0RB_0LA---_1LE0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_800_13 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LE1LD_1LC0LC_0RF0LC_1RB---_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0RE1RD_1RC0RC_0LF0RC_1LB---_0LF1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_800_14 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LF0LD_0LE0LG_1LF---_1RF1RB_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0RF0RD_0RE0RG_1RF---_1LF1LB_1LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_800_15 : ~halts (TM_from_str "1RB0RG_1LC1RA_0LF1LD_1RE0RF_1LC0LF_1RA0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0RF1RD_1LE0LF_1RC0RF_1LA0RE_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_800_16 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RA0LD_1LA1LE_---0LF_0LC0LC_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0LA0RD_1RA1RE_---0RF_0RC0RC_1RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_800_17 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RE1LD_0RD1LB_---0RF_1RA1LG_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0LE1RD_0LD1RB_---0LF_1LA1RG_1LE0RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_800_18 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RE1LD_0RD1LB_1LF1RE_---0RB_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0LE1RD_0LD1RB_1RF1LE_---0LB_0LC0RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_800_19 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RF0LD_1LE1LF_0LC0RC_1RB1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0LF0RD_1RE1RF_0RC0LC_1LB1LA_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_800_20 : ~halts (TM_from_str "1RB0RG_1LC1RA_0RG1LD_0LE0RE_1LF0LF_0LB---_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_0LG1RD_0RE0LE_1RF0RF_0RB---_0LD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_800_21 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LC_0LE0LD_0LF1RA_1RF0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RD0RC_0RE0RD_0RF1LA_1LF0LG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_800_22 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LC_0LE0LD_0LF1RA_1RF1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RD0RC_0RE0RD_0RF1LA_1LF1RE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_800_23 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LC_1LE1LD_1RE1LF_---0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RD0RC_1RE1RD_1LE1RF_---0RG_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_800_24 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD1LC_0LE0RE_0RF0LC_1RB---_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RD1RC_0RE0LE_0LF0RC_1LB---_0LF0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
