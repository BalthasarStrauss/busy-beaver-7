(* CTL7D_1987.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1987) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1987_00 : ~halts (TM_from_str "1RB0LC_0RC0RF_1RD0LG_1RE1LA_1LD0LB_1RG---_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LF_1LD0RG_1LE1RA_1RD0RB_1LG---_1LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1987_01 : ~halts (TM_from_str "1RB0LC_0RC1LF_1RD0LD_0RE0LG_1LA0LB_1RD1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1RF_1LD0RD_0LE0RG_1RA0RB_1LD1RF_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1987_02 : ~halts (TM_from_str "1RB0LC_0RC1RF_0LD1LA_1RE0RG_1LE0LA_1RD0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LF_0RD1RA_1LE0LG_1RE0RA_1LD0LE_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1987_03 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LD1LC_0LE0RA_1RE0RB_0RG1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LF_1RD1RC_0RE0LA_1LE0LB_0LG1LA_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1987_04 : ~halts (TM_from_str "1RB0LC_1LA---_0RD1RD_1RE1RA_1LF1RC_1LG1LF_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_0LD1LD_1LE1LA_1RF1LC_1RG1RF_1LC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1987_05 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LD_0RE1LA_1LG0RF_0LC1LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RD_0LE1RA_1RG0LF_0RC1RF_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1987_06 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LF_0RE1LG_1LC1RF_0RE1LA_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RF_0LE1RG_1RC1LF_0LE1RA_1LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1987_07 : ~halts (TM_from_str "1RB0LC_1LA0LD_0RD---_0LE1LF_1LB0RG_1RE1LC_0RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RD_0LD---_0RE1RF_1RB0LG_1LE1RC_0LF0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1987_08 : ~halts (TM_from_str "1RB0LC_1LA0LG_1LD---_0RE0LE_0RB1RF_0LD0RF_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RG_1RD---_0LE0RE_0LB1LF_0RD0LF_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1987_09 : ~halts (TM_from_str "1RB0LC_1LA1LD_1LB---_0RG0RE_1RF1RD_1LB1RF_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_1RB---_0LG0LE_1LF1LD_1RB1LF_0LE0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1987_10 : ~halts (TM_from_str "1RB0LC_1LA1LF_1RD0LD_0RE0LG_1LA0RF_0LC1LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RF_1LD0RD_0LE0RG_1RA0LF_0RC1RF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1987_11 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LA0LF_1RD1RE_0RA1RG_1RF1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1RA0RF_1LD1LE_0LA1LG_1LF1RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1987_12 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RD1LE_1RA1RF_0RE1LA_0RG---_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1LD1RE_1LA1LF_0LE1RA_0LG---_1LC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1987_13 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD1LD_1LE0LG_1LF1RC_1LA0RF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD1RD_1RE0RG_1RF1LC_1RA0LF_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1987_14 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD0LA_0LD1RE_1RB---_0RG0LB_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1LD0RA_0RD1LE_1LB---_0LG0RB_1LD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1987_15 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LC_1LE0RC_1RA0LE_1LE1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1LD1RC_1RE0LC_1LA0RE_1RE1LG_1LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1987_16 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD0LD_1LE0LF_---0RF_1RB1LB_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_1LD0RD_1RE0RF_---0LF_1LB1RB_1LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1987_17 : ~halts (TM_from_str "1RB0LC_1LB0RA_1RD1LC_1RE0LF_0RF1RC_1RG1LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB0LA_1LD1RC_1LE0RF_0LF1LC_1LG1RA_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1987_18 : ~halts (TM_from_str "1RB0LC_1LB1LA_1RD0LC_1RE---_0RA0RF_0RC0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1RA_1LD0RC_1LE---_0LA0LF_0LC0RG_1RF1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1987_19 : ~halts (TM_from_str "1RB0LC_1LB1RC_1LE0RD_1LA1RA_---1LF_0LA1LG_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1LC_1RE0LD_1RA1LA_---1RF_0RA1RG_0RE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1987_20 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LF0RD_1RC1RE_1LA0RG_0LE0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1RF0LD_1LC1LE_1RA0LG_0RE0LA_0LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1987_21 : ~halts (TM_from_str "1RB0LC_1LC0RB_0RE0LD_1RA1LE_1LF0LA_1LA1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LB_0LE0RD_1LA1RE_1RF0RA_1RA1RG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1987_22 : ~halts (TM_from_str "1RB0LC_1LC0RC_1RF1LD_0LE1LG_0RB0LD_---0RG_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LC_1LF1RD_0RE1RG_0LB0RD_---0LG_1LA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1987_23 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LG0LD_0LE1LA_0RF---_0RB1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RG0RD_0RE1RA_0LF---_0LB1RG_1RA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1987_24 : ~halts (TM_from_str "1RB0LC_1LC0RE_0LD1RC_1LA1LD_0RG1RF_1LD0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_0RD1LC_1RA1RD_0LG1LF_1RD0LA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
