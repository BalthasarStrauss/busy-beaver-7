(* CTL7D_349.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 349) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_349_00 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RG_1RF0LA_0LD1LG_0LC0RA_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD1LG_1LF0RA_0RD1RG_0RC0LA_1LD0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_349_01 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RE_1LA1RB_0LF0LA_0LG0RA_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD0LE_1RA1LB_0RF0RA_0RG0LA_1LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_349_02 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RE_1LE0RG_1LF0RA_1LC1LF_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD0LE_1RE0LG_1RF0LA_1RC1RF_0RA1LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_349_03 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RG_1LE1RC_0LA0LF_1LG1LF_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD0LG_1RE1LC_0RA0RF_1RG1RF_0LA0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_349_04 : ~halts (TM_from_str "1RB0LE_1RC---_1RD1LE_1LA0RG_0LF1LA_1LC0RC_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD1RE_1RA0LG_0RF1RA_1RC0LC_1LF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_349_05 : ~halts (TM_from_str "1RB0LE_1RC---_1RD1LE_1LC0RG_1RC1LF_0RA0LC_0RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD1RE_1RC0LG_1LC1RF_0LA0RC_0LE1LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_349_06 : ~halts (TM_from_str "1RB0LE_1RC---_1RD1RC_1LA0RF_1LC0LA_1RG1RB_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD1LC_1RA0LF_1RC0RA_1LG1LB_1LC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_349_07 : ~halts (TM_from_str "1RB0LE_1RC0LA_0RD0RG_1LE1LF_0LB0RG_1LG---_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_0LD0LG_1RE1RF_0RB0LG_1RG---_0LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_349_08 : ~halts (TM_from_str "1RB0LE_1RC0LA_0RD1RG_1RE0LB_1LF0RA_0RB1LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_0LD1LG_1LE0RB_1RF0LA_0LB1RE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_349_09 : ~halts (TM_from_str "1RB0LE_1RC0LA_1LD0RB_1LD0LA_0LB1LF_1RG0LF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_1RD0LB_1RD0RA_0RB1RF_1LG0RF_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_349_10 : ~halts (TM_from_str "1RB0LE_1RC0LA_1LD0RB_1RB1LD_1RD1LF_0LC0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_1RD0LB_1LB1RD_1LD1RF_0RC0RG_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_349_11 : ~halts (TM_from_str "1RB0LE_1RC0LA_1LD0RG_0RE1LD_---1LF_0LA1LB_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_1RD0LG_0LE1RD_---1RF_0RA1RB_0LF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_349_12 : ~halts (TM_from_str "1RB0LE_1RC0LA_1LD0RG_0RE1LD_---1LF_0LA1LB_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_1RD0LG_0LE1RD_---1RF_0RA1RB_0LF0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_349_13 : ~halts (TM_from_str "1RB0LE_1RC0LA_1RD0RA_1LB0RG_0LF1LF_0LC1LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_1LD0LA_1RB0LG_0RF1RF_0RC1RA_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_349_14 : ~halts (TM_from_str "1RB0LE_1RC0LA_1RD0RF_1LD1LB_0LB1RD_---0RG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_1LD0LF_1RD1RB_0RB1LD_---0LG_1LA1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_349_15 : ~halts (TM_from_str "1RB0LE_1RC0LA_1RD1RA_1LE0LB_1RF1LD_0RG1RC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_1LD1LA_1RE0RB_1LF1RD_0LG1LC_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_349_16 : ~halts (TM_from_str "1RB0LE_1RC0LA_1RD1RF_1LA---_1LF0LC_1LB0RG_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_1LD1LF_1RA---_1RF0RC_1RB0LG_0LB1LF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_349_17 : ~halts (TM_from_str "1RB0LE_1RC0LA_1RD1RG_1LA0RB_1RA1LF_0LD0RF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_1LD1LG_1RA0LB_1LA1RF_0RD0LF_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_349_18 : ~halts (TM_from_str "1RB0LE_1RC0LB_1LD0RG_1RF0LE_1RD1LA_1RB0RE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RB_1RD0LG_1LF0RE_1LD1RA_1LB0LE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_349_19 : ~halts (TM_from_str "1RB0LE_1RC0LB_1RD0RF_1LA0RA_1LD1LB_0RG---_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RB_1LD0LF_1RA0LA_1RD1RB_0LG---_1RG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_349_20 : ~halts (TM_from_str "1RB0LE_1RC0LB_1RD0RG_1LE1RG_0LB1LF_---0LA_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RB_1LD0LG_1RE1LG_0RB1RF_---0RA_0RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_349_21 : ~halts (TM_from_str "1RB0LE_1RC0LC_0LD0RG_---1LE_1LG1LF_0LA0LB_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RC_0RD0LG_---1RE_1RG1RF_0RA0RB_1LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_349_22 : ~halts (TM_from_str "1RB0LE_1RC0LC_1RD0LA_1LA0RF_0LB0RC_1LE0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RC_1LD0RA_1RA0LF_0RB0LC_1RE0LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_349_23 : ~halts (TM_from_str "1RB0LE_1RC0LC_1RD0LB_0LA0RG_1RA0RF_1LC---_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RC_1LD0RB_0RA0LG_1LA0LF_1RC---_1RF1LE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_349_24 : ~halts (TM_from_str "1RB0LE_1RC0LD_0RD---_1RE1LF_1LA1LA_0RG1RA_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RD_0LD---_1LE1RF_1RA1RA_0LG1LA_1LF0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
