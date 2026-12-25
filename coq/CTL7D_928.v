(* CTL7D_928.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 928) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_928_00 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LB0RA_---1LE_1RF1LB_0LE1LG_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RD_1RB0LA_---1RE_1LF1RB_0RE1RG_1RC1RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_928_01 : ~halts (TM_from_str "1RB1LB_1RC0LE_0RD0LF_1LA0RG_0LA1LE_0RA1RF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_0LD0RF_1RA0LG_0RA1RE_0LA1LF_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_928_02 : ~halts (TM_from_str "1RB1LB_1RC0LE_0RD0RA_1LA0RF_0LA1LE_1RG---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_0LD0LA_1RA0LF_0RA1RE_1LG---_0LA1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_928_03 : ~halts (TM_from_str "1RB1LB_1RC0LE_0RD0RA_1LA0RF_0LA1LE_1RG---_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_0LD0LA_1RA0LF_0RA1RE_1LG---_1RC1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_928_04 : ~halts (TM_from_str "1RB1LB_1RC0LE_0RD0RA_1LE0RD_0LA0LF_0LG0LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_0LD0LA_1RE0LD_0RA0RF_0RG0RD_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_928_05 : ~halts (TM_from_str "1RB1LB_1RC0LE_0RD0RF_1LE---_1LB0LB_1RC1RG_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_0LD0LF_1RE---_1RB0RB_1LC1LG_0RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_928_06 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD0RA_0LE1LE_1RF0LD_0RG0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_1RD0LA_0RE1RE_1LF0RD_0LG0LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_928_07 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD0RA_0LE1LE_1RF0LD_0RG1LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_1RD0LA_0RE1RE_1LF0RD_0LG1RC_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_928_08 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD1RA_0LA1LB_1RD1RF_0RG---_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_1RD1LA_0RA1RB_1LD1LF_0LG---_0LE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_928_09 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD0LC_1RE0RF_1LB0LA_0RG---_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_1LD0RC_1LE0LF_1RB0RA_0LG---_0RB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_928_10 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD0RF_1LA---_1LB0LB_1RC1RG_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_1LD0LF_1RA---_1RB0RB_1LC1LG_0RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_928_11 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD0RF_1LA0RB_1RB0LB_0RG1RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_1LD0LF_1RA0LB_1LB0RB_0LG1LE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_928_12 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD0RF_1LA1RC_1LC0LB_1RG0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_1LD0LF_1RA1LC_1RC0RB_1LG0LE_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_928_13 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD0RF_1LE1RG_1LB0LB_1RC---_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_1LD0LF_1RE1LG_1RB0RB_1LC---_0LA0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_928_14 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD0RG_1LA0RB_1RF0LB_1RC---_0RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_1LD0LG_1RA0LB_1LF0RB_1LC---_0LB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_928_15 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD0RG_1LA0RB_1RF0LB_1RC---_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_1LD0LG_1RA0LB_1LF0RB_1LC---_0LD1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_928_16 : ~halts (TM_from_str "1RB1LB_1RC0LE_1RD1RF_1LE1RG_1LB0LB_0LG---_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_1LD1LF_1RE1LG_1RB0RB_0RG---_0LA0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_928_17 : ~halts (TM_from_str "1RB1LB_1RC0LF_0RD0RA_0RE0RG_1LE1LF_0LA1LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RF_0LD0LA_0LE0LG_1RE1RF_0RA1RF_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_928_18 : ~halts (TM_from_str "1RB1LB_1RC0LF_0RD1LG_1LE0RC_0LA---_0RG1LD_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RF_0LD1RG_1RE0LC_0RA---_0LG1RD_0RB1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_928_19 : ~halts (TM_from_str "1RB1LB_1RC0LF_1LD0RA_---0LE_1RG1LB_1LE1LG_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RF_1RD0LA_---0RE_1LG1RB_1RE1RG_0LB0RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_928_20 : ~halts (TM_from_str "1RB1LB_1RC0LF_1LD0RA_---1RE_1LB1LE_1LE0LG_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RF_1RD0LA_---1LE_1RB1RE_1RE0RG_1RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_928_21 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD0LB_1RE---_0LA0RG_0LG0LC_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RF_1LD0RB_1LE---_0RA0LG_0RG0RC_1LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_928_22 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD0LE_1RE0RE_0LA1RG_---0LG_1LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RF_1LD0RE_1LE0LE_0RA1LG_---0RG_1RC0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_928_23 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD0RB_1RE0RG_1LF1RE_0LB0LA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RF_1LD0LB_1LE0LG_1RF1LE_0RB0RA_0RA---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_928_24 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD0RB_1RE1RG_1LF1RE_0LB0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RF_1LD0LB_1LE1LG_1RF1LE_0RB0RA_1LC---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
