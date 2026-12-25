(* CTL7D_249.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 249) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_249_00 : ~halts (TM_from_str "1RB0LB_1RC1LB_1LD0RD_1RE0LA_1LA1RF_0LG0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1RD0LD_1LE0RA_1RA1LF_0RG0LG_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_249_01 : ~halts (TM_from_str "1RB0LB_1RC1LB_1LD0RD_1RE0LA_1LA1RF_1LF1RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1RD0LD_1LE0RA_1RA1LF_1RF1LG_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_249_02 : ~halts (TM_from_str "1RB0LB_1RC1LB_1LD0RD_1RE0LA_1LA1RF_1RB0RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1RD0LD_1LE0RA_1RA1LF_1LB0LG_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_249_03 : ~halts (TM_from_str "1RB0LB_1RC1LB_1LD0RD_1RE0LA_1LA1RF_1RB0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1RD0LD_1LE0RA_1RA1LF_1LB0LG_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_249_04 : ~halts (TM_from_str "1RB0LB_1RC1LB_1LD0RD_1RE0LA_1LA1RF_1RB0RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1RD0LD_1LE0RA_1RA1LF_1LB0LG_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_249_05 : ~halts (TM_from_str "1RB0LB_1RC1LB_1LD0RD_1RE0LA_1LA1RF_1RB1RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1RD0LD_1LE0RA_1RA1LF_1LB1LG_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_249_06 : ~halts (TM_from_str "1RB0LB_1RC1LB_1LD0RD_1RE0LA_1LA1RF_1RB1RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1RD0LD_1LE0RA_1RA1LF_1LB1LG_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_249_07 : ~halts (TM_from_str "1RB0LB_1RC1LB_1LD0RD_1RE0LA_1LG1RF_1RB0RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1RD0LD_1LE0RA_1RG1LF_1LB0LE_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_249_08 : ~halts (TM_from_str "1RB0LB_1RC1LB_1LD0RE_1LG0LE_0RA1LF_1RG---_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1RD0LE_1RG0RE_0LA1RF_1LG---_0RA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_249_09 : ~halts (TM_from_str "1RB0LB_1RC1LB_1RD0LC_1LA1RE_0RF0RB_1RG0LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1LD0RC_1RA1LE_0LF0LB_1LG0RB_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_249_10 : ~halts (TM_from_str "1RB0LB_1RC1LB_1RD0LC_1LA1RE_0RF0RB_1RG0LB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1LD0RC_1RA1LE_0LF0LB_1LG0RB_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_249_11 : ~halts (TM_from_str "1RB0LB_1RC1LB_1RD0LC_1LA1RE_1RF0RB_1RG1RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1LD0RC_1RA1LE_1LF0LB_1LG1LD_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_249_12 : ~halts (TM_from_str "1RB0LB_1RC1LB_1RD0LC_1LE1RF_1RG0LB_0RE0RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1LD0RC_1RE1LF_1LG0RB_0LE0LB_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_249_13 : ~halts (TM_from_str "1RB0LB_1RC1LB_1RD0LE_1LA1RG_---1LF_0LB1LC_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1LD0RE_1RA1LG_---1RF_0RB1RC_0LA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_249_14 : ~halts (TM_from_str "1RB0LB_1RC1LB_1RD0RE_0LC1RF_1LE0LA_---1RG_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1LD0LE_0RC1LF_1RE0RA_---1LG_0LC1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_249_15 : ~halts (TM_from_str "1RB0LB_1RC1LB_1RD0RE_0LE0RF_1LE0LA_0LA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1LD0LE_0RE0LF_1RE0RA_0RA1LG_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_249_16 : ~halts (TM_from_str "1RB0LB_1RC1LB_1RD0RE_0LE1RG_0RF0LA_1LD1LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1LD0LE_0RE1LG_0LF0RA_1RD1RB_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_249_17 : ~halts (TM_from_str "1RB0LB_1RC1LB_1RD0RE_0LE1RG_0RF0LA_1LD1RB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1LD0LE_0RE1LG_0LF0RA_1RD1LB_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_249_18 : ~halts (TM_from_str "1RB0LB_1RC1LB_1RD0RE_1RE0RF_1LE0LA_0LD1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1LD0LE_1LE0LF_1RE0RA_0RD1LG_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_249_19 : ~halts (TM_from_str "1RB0LB_1RC1LB_1RD0RE_1RE0RF_1LE0LA_0RA1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1LD0LE_1LE0LF_1RE0RA_0LA1LG_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_249_20 : ~halts (TM_from_str "1RB0LB_1RC1LB_1RD0RE_1RE0RF_1LE0LA_1LE1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1LD0LE_1LE0LF_1RE0RA_1RE1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_249_21 : ~halts (TM_from_str "1RB0LB_1RC1LB_1RD0RE_1RE0RF_1LE0LA_1RA1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1LD0LE_1LE0LF_1RE0RA_1LA1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_249_22 : ~halts (TM_from_str "1RB0LB_1RC1LD_1LB0LF_1RF1LE_1LC0RC_0LA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RD_1RB0RF_1LF1RE_1RC0LC_0RA0LG_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_249_23 : ~halts (TM_from_str "1RB0LB_1RC1LD_1LD1LC_1LE0LA_1RF---_0LC0RG_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RD_1RD1RC_1RE0RA_1LF---_0RC0LG_1LF1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_249_24 : ~halts (TM_from_str "1RB0LB_1RC1LE_1RD---_1RE0RF_0LF1RA_0LA0RG_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RE_1LD---_1LE0LF_0RF1LA_0RA0LG_1RE1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
