(* CTL7D_5980.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5980) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5980_00 : ~halts (TM_from_str "1RB0RB_0RC1LE_1RD0LB_1LB1RC_0LB1LF_0LA1LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RE_1LD0RB_1RB1LC_0RB1RF_0RA1RG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5980_01 : ~halts (TM_from_str "1RB0RB_0RC1LF_1RD0LB_1LE1RD_0LA1LC_0LG1LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1RF_1LD0RB_1RE1LD_0RA1RC_0RG1RE_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5980_02 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1RD_1RA0LE_0LF1LE_1LG1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1LD_1LA0RE_0RF1RE_1RG1RC_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5980_03 : ~halts (TM_from_str "1RB0RB_1LA1RC_1RD0LA_1LE0LF_---1LF_1RG1LG_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RA1LC_1LD0RA_1RE0RF_---1RF_1LG1RG_0LC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5980_04 : ~halts (TM_from_str "1RB0RB_1LC0LD_1LF1LA_0RE0LD_1RA1LF_1LE1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RD_1RF1RA_0LE0RD_1LA1RF_1RE1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5980_05 : ~halts (TM_from_str "1RB0RB_1LC0LE_0RE1LD_1LB1LF_0RA1RA_1LG0LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RE_0LE1RD_1RB1RF_0LA1LA_1RG0RC_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5980_06 : ~halts (TM_from_str "1RB0RB_1LC0RA_0LA1LD_0LE0LF_1LA0RG_0LC1LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LA_0RA1RD_0RE0RF_1RA0LG_0RC1RE_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5980_07 : ~halts (TM_from_str "1RB0RB_1LC0RB_1LD1RA_0LC1LE_1LF1LG_1RC---_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LB_1RD1LA_0RC1RE_1RF1RG_1LC---_0LG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5980_08 : ~halts (TM_from_str "1RB0RB_1LC0RC_1LD1RC_1LA1LE_0LG0LF_0RC0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LC_1RD1LC_1RA1RE_0RG0RF_0LC0RA_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5980_09 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LA0LD_0LE1LE_0LB0LF_---0LG_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1RA0RD_0RE1RE_0RB0RF_---0RG_0LC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5980_10 : ~halts (TM_from_str "1RB0RB_1LC1RD_1LE1LD_0RE0RB_1LF0RA_0LG---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LD_1RE1RD_0LE0LB_1RF0LA_0RG---_1RA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5980_11 : ~halts (TM_from_str "1RB0RB_1LC1RE_0LG1LD_1RE---_1LB0RF_0LB0RE_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_0RG1RD_1LE---_1RB0LF_0RB0LE_1RE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5980_12 : ~halts (TM_from_str "1RB0RB_1LC1RG_1LD0RA_1LE0RA_0LF---_1LA0LC_0RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_1RD0LA_1RE0LA_0RF---_1RA0RC_0LD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5980_13 : ~halts (TM_from_str "1RB0RB_1RC1RA_0LD1RD_0RF1LE_1LG1LC_0RA---_0LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LA_0RD1LD_0LF1RE_1RG1RC_0LA---_0RF0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5980_14 : ~halts (TM_from_str "1RB0RC_0LA1RB_1RD1RF_1LE1LD_0RA0LD_1RG1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RA1LB_1LD1LF_1RE1RD_0LA0RD_1LG1LA_---0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5980_15 : ~halts (TM_from_str "1RB0RC_0LC1RC_1LE1RD_1LC0RD_1LB1LF_0LG1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1LC_1RE1LD_1RC0LD_1RB1RF_0RG1RA_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5980_16 : ~halts (TM_from_str "1RB0RC_0RC0LG_1RD0LF_1LE0LB_1LF0LD_1RA---_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RG_1LD0RF_1RE0RB_1RF0RD_1LA---_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5980_17 : ~halts (TM_from_str "1RB0RC_0RC1LE_0RD1RC_1LA1LE_1RF1LD_1RA0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RE_0LD1LC_1RA1RE_1LF1RD_1LA0RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5980_18 : ~halts (TM_from_str "1RB0RC_0RC1LF_1LD1RG_1RE0LB_---1RC_1LA1LB_0RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RF_1RD1LG_1LE0RB_---1LC_1RA1RB_0LF1LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5980_19 : ~halts (TM_from_str "1RB0RC_1LA0RE_0LC1RD_0RB---_0RF0LE_1LG0RD_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0LE_0RC1LD_0LB---_0LF0RE_1RG0LD_0RF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5980_20 : ~halts (TM_from_str "1RB0RC_1LB1RA_1LD0LF_1LE---_0RB1LC_1LG0RA_1LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RB1LA_1RD0RF_1RE---_0LB1RC_1RG0LA_1RC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5980_21 : ~halts (TM_from_str "1RB0RC_1LC0RC_1RE1RD_1LF1RC_1LB---_0RA0LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LC_1LE1LD_1RF1LC_1RB---_0LA0RG_0RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5980_22 : ~halts (TM_from_str "1RB0RC_1LC0RF_0RE1LD_0LB0LG_0RA0LC_1RE1RF_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_0LE1RD_0RB0RG_0LA0RC_1LE1LF_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5980_23 : ~halts (TM_from_str "1RB0RC_1LC0RG_0LE0LD_0RB0LE_1RF0LG_0RA---_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_0RE0RD_0LB0RE_1LF0RG_0LA---_0RD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5980_24 : ~halts (TM_from_str "1RB0RC_1LC1RD_0LE0LD_0RB1RB_0RD1LF_0LG1LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LD_0RE0RD_0LB1LB_0LD1RF_0RG1RA_---1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
