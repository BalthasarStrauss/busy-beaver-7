(* CTL7D_5987.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5987) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5987_00 : ~halts (TM_from_str "1RB1LG_0LC0LA_1LD1RC_0RE1LB_---1RF_0RC0RF_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0RA_1RD1LC_0LE1RB_---1LF_0LC0LF_1RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5987_01 : ~halts (TM_from_str "1RB1LG_0RC0LD_0RD0RB_1RE0LF_1LB0LE_0LA0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RD_0LD0LB_1LE0RF_1RB0RE_0RA0LG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5987_02 : ~halts (TM_from_str "1RB1LG_0RC0LE_0RD0LA_1LE1RD_1LF1LC_1RB---_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_0LD0RA_1RE1LD_1RF1RC_1LB---_0RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5987_03 : ~halts (TM_from_str "1RB1LG_0RC1RB_0LD0RB_0RE---_1LF0LA_1LA1RB_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_0RD0LB_0LE---_1RF0RA_1RA1LB_1RC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5987_04 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RD---_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_1RD1RA_0RC0RE_1LF0LA_1LD---_0RA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5987_05 : ~halts (TM_from_str "1RB1LG_1LC0RC_1RF0LD_1LE1LF_0RE0RD_1RB0LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LC_1LF0RD_1RE1RF_0LE0LD_1LB0RA_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5987_06 : ~halts (TM_from_str "1RB1LG_1LC0RF_---0LD_0RD1LE_1RB0LA_1RE1LF_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_---0RD_0LD1RE_1LB0RA_1LE1RF_0RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5987_07 : ~halts (TM_from_str "1RB1LG_1RC0LA_1LD0RC_1LE1LB_0LD0LF_1RG0RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RA_1RD0LC_1RE1RB_0RD0RF_1LG0LB_1LE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5987_08 : ~halts (TM_from_str "1RB1LG_1RC0RB_1RD0LE_1LE1RD_0RC1LF_1LA1LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LB_1LD0RE_1RE1LD_0LC1RF_1RA1RC_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5987_09 : ~halts (TM_from_str "1RB1LG_1RC0RC_0RD1LD_1LE0RA_1LF1RE_1LA0LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LC_0LD1RD_1RE0LA_1RF1LE_1RA0RF_0LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5987_10 : ~halts (TM_from_str "1RB1LG_1RC1RG_1LD1RA_1LF1RE_1LA1RD_---0LG_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LG_1RD1LA_1RF1LE_1RA1LD_---0RG_0LD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5987_11 : ~halts (TM_from_str "1RB1RA_0RC0LE_0RD0RB_1RE0LA_1LF---_0LD1LG_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RE_0LD0LB_1LE0RA_1RF---_0RD1RG_0RD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5987_12 : ~halts (TM_from_str "1RB1RA_0RC1RE_0RD0RD_0RE0RG_1LF---_0LF1LA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LE_0LD0LD_0LE0LG_1RF---_0RF1RA_1RG0LC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5987_13 : ~halts (TM_from_str "1RB1RA_1LC0LF_0LE1LD_1LB0LD_1RA---_0RF0RG_1LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_0RE1RD_1RB0RD_1LA---_0LF0LG_1RF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5987_14 : ~halts (TM_from_str "1RB1RA_1LC1LA_0RG0LD_0LE0RD_1LF---_1LB0LC_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RA_0LG0RD_0RE0LD_1RF---_1RB0RC_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5987_15 : ~halts (TM_from_str "1RB1RA_1LC1LE_0LG0LD_0RE0LC_0LF0RA_0RB---_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_0RG0RD_0LE0RC_0RF0LA_0LB---_0LA0RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5987_16 : ~halts (TM_from_str "1RB1RA_1LC1LE_0LG0LD_1RE0LC_1LF0LG_---0RA_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_0RG0RD_1LE0RC_1RF0RG_---0LA_0LA0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5987_17 : ~halts (TM_from_str "1RB1RA_1LC1LF_0LE0LD_0RB1RG_0RA0LF_---0RA_0LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_0RE0RD_0LB1LG_0LA0RF_---0LA_0RG0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5987_18 : ~halts (TM_from_str "1RB1RA_1LC1RA_0LG0LD_1RE1LF_0RB---_1LA0LC_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LA_0RG0RD_1LE1RF_0LB---_1RA0RC_0LD0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5987_19 : ~halts (TM_from_str "1RB1RA_1LC1RA_0RF0LD_1LA1LE_0LF0LC_0RB1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LA_0LF0RD_1RA1RE_0RF0RC_0LB1LG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5987_20 : ~halts (TM_from_str "1RB1RA_1LC1RA_1RE0LD_0RE1LG_0RF---_1RA0LE_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LA_1LE0RD_0LE1RG_0LF---_1LA0RE_0RF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5987_21 : ~halts (TM_from_str "1RB1RA_1LC1RB_1RF1LD_1LA1LE_0LG0LC_0RA0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LB_1LF1RD_1RA1RE_0RG0RC_0LA0LA_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5987_22 : ~halts (TM_from_str "1RB1RA_1LC1RD_0RD0LD_0RE1LG_1RF1LF_1LA0LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LD_0LD0RD_0LE1RG_1LF1RF_1RA0RC_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5987_23 : ~halts (TM_from_str "1RB1RA_1RC1RF_1RD0LE_1LE0RC_0RA0LF_1LG1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LF_1LD0RE_1RE0LC_0LA0RF_1RG1RD_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5987_24 : ~halts (TM_from_str "1RB1RB_1RC1RG_1RD0RG_1RE0LB_1LF0LE_0LB0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LG_1LD0LG_1LE0RB_1RF0RE_0RB0RE_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
