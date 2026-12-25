(* CTL7D_344.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 344) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_344_00 : ~halts (TM_from_str "1RB0LE_1LC0RE_0RF1RD_0LD1LA_1RF1LD_1RA1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_0LF1LD_0RD1RA_1LF1RD_1LA1LG_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_344_01 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LA0LD_0LB0LE_0LG0RF_1LC1RF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1RA0RD_0RB0RE_0RG0LF_1RC1LF_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_344_02 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LA0LD_0LB0LE_1LG0RF_1LC1RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1RA0RD_0RB0RE_1RG0LF_1RC1LF_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_344_03 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LA0LD_0RE0LE_0LF0RG_0LB---_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1RA0RD_0LE0RE_0RF0LG_0RB---_1RC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_344_04 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LA0LD_1LC0LE_0LG0RF_1LC1RF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1RA0RD_1RC0RE_0RG0LF_1RC1LF_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_344_05 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LB0RD_0RB1RE_1LF1LG_0LA0LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1RB0LD_0LB1LE_1RF1RG_0RA0RE_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_344_06 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LC0RD_0RB1RE_1LF1LG_0LA0LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1RC0LD_0LB1LE_1RF1RG_0RA0RE_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_344_07 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LD0LC_1LA0LA_0LG0RF_1LD1RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1RD0RC_1RA0RA_0RG0LF_1RD1LF_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_344_08 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LD0LC_1LA0LA_1LG0RF_1LD1RF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1RD0RC_1RA0RA_1RG0LF_1RD1LF_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_344_09 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LD0LD_1RA0LG_0RC1RF_1RA---_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1RD0RD_1LA0RG_0LC1LF_1LA---_0LC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_344_10 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LG0RD_0RB1RE_1LF0RD_0LA0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1RG0LD_0LB1LE_1RF0LD_0RA0RE_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_344_11 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RD0LD_1RA0LC_0RF0RG_0LC1RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1LD0RD_1LA0RC_0LF0LG_0RC1LF_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_344_12 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RD0LD_1RA0LC_1RF0RG_1RA1RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1LD0RD_1LA0RC_1LF0LG_1LA1LB_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_344_13 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LA0LD_1LE0LA_0RB0RG_1RB1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_0RA0RD_1RE0RA_0LB0LG_1LB1LE_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_344_14 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD0LB_0LE1LG_1RF0LE_0RA0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD0RB_0RE1RG_1LF0RE_0LA0RC_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_344_15 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD0LB_0RA0LG_1RF1LE_0RA0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD0RB_0LA0RG_1LF1RE_0LA0RC_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_344_16 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD0LC_1LE0LD_1LA0LG_1RB0RF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD0RC_1RE0RD_1RA0RG_1LB0LF_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_344_17 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LE1RD_---0RC_1LA0LA_1RB0RG_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RE1LD_---0LC_1RA0RA_1LB0LG_0RE0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_344_18 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LE1RD_0RG1RC_1LA0LA_1RB---_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RE1LD_0LG1LC_1RA0RA_1LB---_1RC1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_344_19 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RA0LD_0RE0LG_0RB1RC_1RA---_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1LA0RD_0LE0RG_0LB1LC_1LA---_0RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_344_20 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RD1RC_1LA0RD_1LA0LA_1RB0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1LD1LC_1RA0LD_1RA0RA_1LB0LG_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_344_21 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RE1RD_0LG0RC_1LA1RB_0RD---_0LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1LE1LD_0RG0LC_1RA1LB_0LD---_0RE0RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_344_22 : ~halts (TM_from_str "1RB0LE_1LC0RG_---0RD_0LA1LE_1LF1LD_1LA1RF_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_---0LD_0RA1RE_1RF1RD_1RA1LF_0LC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_344_23 : ~halts (TM_from_str "1RB0LE_1LC0RG_---0RD_1LE1LE_1LF1LD_1LA1RF_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_---0LD_1RE1RE_1RF1RD_1RA1LF_0LC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_344_24 : ~halts (TM_from_str "1RB0LE_1LC0RG_---0RD_1RE1LE_1LF1LD_1LA1RF_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_---0LD_1LE1RE_1RF1RD_1RA1LF_0LC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
