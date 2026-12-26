(* CTL7D_1886.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1886) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1886_00 : ~halts (TM_from_str "1RB1LA_1RC0RG_1LD0RA_1LB1LE_0LD0RF_---1LE_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LG_1RD0LA_1RB1RE_0RD0LF_---1RE_0LF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1886_01 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LA0LF_0RG1LE_1RF0LC_---0RD_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RA0RF_0LG1RE_1LF0RC_---0LD_1RD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1886_02 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LA1LC_---0LE_1RF0LB_1RF0RG_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RA1RC_---0RE_1LF0RB_1LF0LG_0RG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1886_03 : ~halts (TM_from_str "1RB1LA_1RC1LD_1LD0RE_0RG0LA_1RF1LE_---0RD_1LC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RD_1RD0LE_0LG0RA_1LF1RE_---0LD_1RC1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1886_04 : ~halts (TM_from_str "1RB1LA_1RC1RF_1LD0RA_1LB1LE_0LD0RD_0RG1RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LF_1RD0LA_1RB1RE_0RD0LD_0LG1LC_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1886_05 : ~halts (TM_from_str "1RB1LB_0LC0LA_1LF1LD_1RE1LA_---1LF_1RG1RF_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_1RF1RD_1LE1RA_---1RF_1LG1LF_1LA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1886_06 : ~halts (TM_from_str "1RB1LB_0LC0LA_1RF1LD_1RE1LA_---1RF_1RG1RF_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RA_1LF1RD_1LE1RA_---1LF_1LG1LF_1RG0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1886_07 : ~halts (TM_from_str "1RB1LB_0LC0LG_1RD1LC_1LF1RE_0RD1RE_1LA---_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RG_1LD1RC_1RF1LE_0LD1LE_1RA---_1RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1886_08 : ~halts (TM_from_str "1RB1LB_1LA0RC_1LD1RC_0RF1LE_1LB0LD_1LC1RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0LC_1RD1LC_0LF1RE_1RB0RD_1RC1LG_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1886_09 : ~halts (TM_from_str "1RB1LB_1LA0RC_1RE1LD_0LD1LA_0LA0RF_1RG1RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA0LC_1LE1RD_0RD1RA_0RA0LF_1LG1LB_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1886_10 : ~halts (TM_from_str "1RB1LB_1LC0LA_0RD1LB_0RG0RE_1RF1LE_---1RG_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RA_0LD1RB_0LG0LE_1LF1RE_---1LG_1RA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1886_11 : ~halts (TM_from_str "1RB1LB_1LC0RE_0RG0LD_1LA0LE_1RF1LD_0RB1RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0LE_0LG0RD_1RA0RE_1LF1RD_0LB1LD_---0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1886_12 : ~halts (TM_from_str "1RB1LB_1LC1LA_0RD0LB_1RG1RE_1RF1RG_---1LA_1LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RA_0LD0RB_1LG1LE_1LF1LG_---1RA_1RF0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1886_13 : ~halts (TM_from_str "1RB1LB_1RC0LA_0RD1LG_1RE---_1RF0RG_1LB0RD_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_0LD1RG_1LE---_1LF0LG_1RB0LD_1LE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1886_14 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1RF_1RE0LF_1LA---_0RG0RA_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1LD1LF_1LE0RF_1RA---_0LG0LA_0RA0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1886_15 : ~halts (TM_from_str "1RB1LB_1RC0LB_1LA0RD_0RB1RE_1RF0RA_1LG0RG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RB_1RA0LD_0LB1LE_1LF0LA_1RG0LG_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1886_16 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LA0RF_0LE0LB_1RA0RF_0LE1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RD_1RA0LF_0RE0RB_1LA0LF_0RE1LG_1LE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1886_17 : ~halts (TM_from_str "1RB1LB_1RC0LD_1LA1LE_1LB0LA_1LA0RF_---1RG_1RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RD_1RA1RE_1RB0RA_1RA0LF_---1LG_1LE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1886_18 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD1RA_0LD1LB_1RD1RF_0RG---_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_1RD1LA_0RD1RB_1LD1LF_0LG---_0LE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1886_19 : ~halts (TM_from_str "1RB1LB_1RC0LF_1LD1LG_1RE0LD_0LB0RF_1LD1RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RF_1RD1RG_1LE0RD_0RB0LF_1RD1LA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1886_20 : ~halts (TM_from_str "1RB1LB_1RC0RD_1LA0RF_0RA0LE_1LD0RE_1RA1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LD_1RA0LF_0LA0RE_1RD0LE_1LA1LG_0RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1886_21 : ~halts (TM_from_str "1RB1LB_1RC0RF_1LD0RB_1LE0LC_0RA0LD_1RE0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LF_1RD0LB_1RE0RC_0LA0RD_1LE0LG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1886_22 : ~halts (TM_from_str "1RB1LB_1RC0RF_1LD0RG_1RB1LE_0RB1LC_1RA0LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LF_1RD0LG_1LB1RE_0LB1RC_1LA0RC_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1886_23 : ~halts (TM_from_str "1RB1LB_1RC1RE_1LD0RC_1LE1LB_1RF0LA_0RF1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LE_1RD0LC_1RE1RB_1LF0RA_0LF1LG_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1886_24 : ~halts (TM_from_str "1RB1LB_1RC1RE_1RD0RF_1LE0LA_1RG0LD_1RA---_1LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LE_1LD0LF_1RE0RA_1LG0RD_1LA---_1RB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
