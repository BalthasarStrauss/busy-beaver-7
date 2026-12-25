(* CTL7D_761.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 761) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_761_00 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD0LE_1RE1LF_1LC1LB_---0RG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_1LD0RE_1LE1RF_1RC1RB_---0LG_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_761_01 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD0LE_1RE1RB_1LC1LB_---0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_1LD0RE_1LE1LB_1RC1RB_---0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_761_02 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD0LE_1RE1RB_1LC1LB_---1RG_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_1LD0RE_1LE1LB_1RC1RB_---1LG_1RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_761_03 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD0LE_1RE1RB_1LC1LB_1RA0RF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_1LD0RE_1LE1LB_1RC1RB_1LA0LF_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_761_04 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD0LE_1RE1RB_1LC1LB_1RA0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_1LD0RE_1LE1LB_1RC1RB_1LA0LF_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_761_05 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD0RA_0LE---_1LG1LF_1LB1LE_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_1LD0LA_0RE---_1RG1RF_1RB1RE_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_761_06 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD1LD_1RE0RA_1LF0RD_1LB0LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_1LD1RD_1LE0LA_1RF0LD_1RB0RE_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_761_07 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD1RA_1LE0LB_0LA0LD_0RE0RF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_1LD1LA_1RE0RB_0RA0RD_0LE0LF_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_761_08 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD1RA_1LE1LG_1RA0LF_0LD---_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_1LD1LA_1RE1RG_1LA0RF_0RD---_0LB0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_761_09 : ~halts (TM_from_str "1RB0RG_0RC0LG_1RD---_1RE0LF_1LF1RE_0LB1LG_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RG_1LD---_1LE0RF_1RF1LE_0RB1RG_1LA1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_761_10 : ~halts (TM_from_str "1RB0RG_0RC0LG_1RD0LE_1RE0RF_1LC1LB_0LA---_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RG_1LD0RE_1LE0LF_1RC1RB_0RA---_1LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_761_11 : ~halts (TM_from_str "1RB0RG_0RC0LG_1RD0LE_1RE1RF_1LC1LB_0RC---_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RG_1LD0RE_1LE1LF_1RC1RB_0LC---_1LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_761_12 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD0LA_0LE0RB_1RF0LC_0RA0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD0RA_0RE0LB_1LF0RC_0LA0RE_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_761_13 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD1RB_0LE0LD_0RF0LC_1RF0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD1LB_0RE0RD_0LF0RC_1LF0LA_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_761_14 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD1RB_0LE0LD_0RF0LC_1RF1LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD1LB_0RE0RD_0LF0RC_1LF1RC_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_761_15 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD1RD_0LE0LC_0LF0LC_1RF0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD1LD_0RE0RC_0RF0RC_1LF0LB_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_761_16 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD1RD_0LE0LC_0LF0LC_1RF0RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD1LD_0RE0RC_0RF0RC_1LF0LB_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_761_17 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD1RD_0LE1LD_0LF0LC_1RF0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD1LD_0RE1RD_0RF0RC_1LF0LB_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_761_18 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD1RD_0LE1LD_0LF0LC_1RF0RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD1LD_0RE1RD_0RF0RC_1LF0LB_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_761_19 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD1RD_0LE1RC_0LF0LC_1RF0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD1LD_0RE1LC_0RF0RC_1LF0LB_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_761_20 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD1RD_0LE1RC_0LF0LC_1RF0RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD1LD_0RE1LC_0RF0RC_1LF0LB_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_761_21 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD1RD_0LE1RD_0LF0LC_1RF0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD1LD_0RE1LD_0RF0RC_1LF0LB_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_761_22 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD1RD_0LE1RD_0LF0LC_1RF0RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD1LD_0RE1LD_0RF0RC_1LF0LB_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_761_23 : ~halts (TM_from_str "1RB0RG_0RC0RA_1LD1RG_1LE---_1RB0LF_0RG0LE_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_1RD1LG_1RE---_1LB0RF_0LG0RE_0RD0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_761_24 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0LE_1RE0LC_1LF0LB_1RC1LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_1LD0RE_1LE0RC_1RF0RB_1LC1RE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
