(* CTL7D_3987.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3987) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3987_00 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD0LE_0LA1RB_1LE1LF_1LG---_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LB_1RD0RE_0RA1LB_1RE1RF_1RG---_0LD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3987_01 : ~halts (TM_from_str "1RB0LB_0RC1LC_0RD0LG_1LD0RE_1LF1RA_1LA---_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_0LD0RG_1RD0LE_1RF1LA_1RA---_1LB1RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3987_02 : ~halts (TM_from_str "1RB0LB_0RC1LC_1LD0RF_0LE1LG_1LF1RE_0LA1LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1RD0LF_0RE1RG_1RF1LE_0RA1RF_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3987_03 : ~halts (TM_from_str "1RB0LB_0RC1RD_0LD1LC_1LE0RG_---0LF_1RA1LF_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LD_0RD1RC_1RE0LG_---0RF_1LA1RF_0LE1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3987_04 : ~halts (TM_from_str "1RB0LB_0RC1RE_1RD1RE_1LE---_0RB0LF_1LG0LC_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LE_1LD1LE_1RE---_0LB0RF_1RG0RC_0RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3987_05 : ~halts (TM_from_str "1RB0LB_1LC---_1RE0LD_1RE1RG_1RF1RG_0RA1LF_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC---_1LE0RD_1LE1LG_1LF1LG_0LA1RF_0LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3987_06 : ~halts (TM_from_str "1RB0LB_1LC0LA_1RD1RC_1LA0RE_1RF1RG_1LC1RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RA_1LD1LC_1RA0LE_1LF1LG_1RC1LD_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3987_07 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LF0LD_1RE1LB_1RA0LF_0LG1RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_0RF0RD_1LE1RB_1LA0RF_0RG1LF_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3987_08 : ~halts (TM_from_str "1RB0LB_1LC1LB_1RD1LA_1RF0RE_1RD0RA_0LB0RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RB_1LD1RA_1LF0LE_1LD0LA_0RB0LG_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3987_09 : ~halts (TM_from_str "1RB0LB_1LC1LD_---0RD_1LA0LE_1LF0RF_1RG0LD_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RD_---0LD_1RA0RE_1RF0LF_1LG0RD_1LE1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3987_10 : ~halts (TM_from_str "1RB0LB_1LC1LG_1LA1LD_0LE---_0RF0RG_0RG0LE_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RG_1RA1RD_0RE---_0LF0LG_0LG0RE_1RB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3987_11 : ~halts (TM_from_str "1RB0LB_1LC1RD_0LD0RD_0RE1LE_0LF1RF_1LA0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LD_0RD0LD_0LE1RE_0RF1LF_1RA0LG_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3987_12 : ~halts (TM_from_str "1RB0LB_1LC1RD_1LG1RA_1LE0RG_0RF0LD_---1RC_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LD_1RG1LA_1RE0LG_0LF0RD_---1LC_1LF1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3987_13 : ~halts (TM_from_str "1RB0LB_1LC1RE_---0LD_0RE0LG_0LF1RA_1LD0RF_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_---0RD_0LE0RG_0RF1LA_1RD0LF_0RA0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3987_14 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LD0LC_1LE0RB_1RF0LG_1RA0RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_0RD0RC_1RE0LB_1LF0RG_1LA0LE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3987_15 : ~halts (TM_from_str "1RB0LB_1RC---_0RD1LF_1RE0LF_0RF1RC_1LG0RA_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC---_0LD1RF_1LE0RF_0LF1LC_1RG0LA_0RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3987_16 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LA0RE_1RA1LF_0LD0LG_0LG1LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RD_1RA0LE_1LA1RF_0RD0RG_0RG1RB_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3987_17 : ~halts (TM_from_str "1RB0LB_1RC0LG_1RD---_1LE0RA_1LF1LF_1LG0RB_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_1LD---_1RE0LA_1RF1RF_1RG0LB_0LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3987_18 : ~halts (TM_from_str "1RB0LB_1RC0RF_1LD1LC_1LE0LA_1RF0LG_0LC0RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LF_1RD1RC_1RE0RA_1LF0RG_0RC0LE_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3987_19 : ~halts (TM_from_str "1RB0LB_1RC1LA_0RD0RC_1LA0LE_1LE1LF_0LG---_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_0LD0LC_1RA0RE_1RE1RF_0RG---_0LB0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3987_20 : ~halts (TM_from_str "1RB0LB_1RC1LG_1RD0LA_1LE0RD_0LB1LF_0LB1LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RG_1LD0RA_1RE0LD_0RB1RF_0RB1RA_---0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3987_21 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD0LA_1RA1LC_1RF0RB_1LF1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LE_1RD0RA_1LA1RC_1LF0LB_1RF1LG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3987_22 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LG1LD_0LE0LG_1RA0LE_0RD---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LF_1RG1RD_0RE0RG_1LA0RE_0LD---_1RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3987_23 : ~halts (TM_from_str "1RB0LC_0LC0RG_1LD1LD_0LE0LF_1RF0RC_1RA0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LG_1RD1RD_0RE0RF_1LF0LC_1LA0RC_0LE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3987_24 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0LF_0LE1LG_1LC1RF_0RE1LA_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD0RF_0RE1RG_1RC1LF_0LE1RA_1LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
