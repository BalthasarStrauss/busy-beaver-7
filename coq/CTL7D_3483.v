(* CTL7D_3483.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3483) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3483_00 : ~halts (TM_from_str "1RB1LD_1LC1LD_1LA0RD_0LE1LD_1RF0LF_0RC1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RD_1RA0LD_0RE1RD_1LF0RF_0LC1RG_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3483_01 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LG1RD_1LA0LA_0RC1RF_0RB1LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1RG1LD_1RA0RA_0LC1LF_0LB1RB_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3483_02 : ~halts (TM_from_str "1RB1LD_1RC0LB_1LA0RG_1RE0LB_1RF0RF_0LA1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RB_1RA0LG_1LE0RB_1LF0LF_0RA1LE_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3483_03 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LC_0LE0LA_1RF0LC_0RG---_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RC_0RE0RA_1LF0RC_0LG---_0LB1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3483_04 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA1RG_1RD0LC_1RF0RC_1RB0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA1LG_1LD0RC_1LF0LC_1LB0RE_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3483_05 : ~halts (TM_from_str "1RB1LD_1RC0RE_1RD1RE_1LA0LA_0RF1RB_---0RG_1LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1LD1LE_1RA0RA_0LF1LB_---0LG_1RC1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3483_06 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LD1LD_1LA0LE_1LG1RF_1LE1RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RD1RD_1RA0RE_1RG1LF_1RE1LB_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3483_07 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LE_0RE0RC_0LF1RA_1RD1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RE_0LE0LC_0RF1LA_1LD1RE_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3483_08 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0RD_1RB0LE_1RF0LD_1RB---_0LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0LD_1LB0RE_1LF0RD_1LB---_0RA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3483_09 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA1LA_---0LE_1LF1LA_1LA0RD_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA1RA_---0RE_1RF1RA_1RA0LD_1RC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3483_10 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LD0RB_0LE0LD_1RF0RB_1RE1LA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RD0LB_0RE0RD_1LF0LB_1LE1RA_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3483_11 : ~halts (TM_from_str "1RB1LD_1RC1LD_1LB0RE_0LA0LB_1LF1RF_1RG1RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RD_1RB0LE_0RA0RB_1RF1LF_1LG1LC_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3483_12 : ~halts (TM_from_str "1RB1LD_1RC1RD_1LA0RE_0LA0LB_0LA1RF_0RG0LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LD_1RA0LE_0RA0RB_0RA1LF_0LG0RC_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3483_13 : ~halts (TM_from_str "1RB1LE_0LC---_1RA0LD_1RE0LG_1RF0RD_1LG0RC_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC---_1LA0RD_1LE0RG_1LF0LD_1RG0LC_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3483_14 : ~halts (TM_from_str "1RB1LE_0LC0LE_0RG0RD_1LA1RB_1LD0LF_1LB0RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0RE_0LG0LD_1RA1LB_1RD0RF_1RB0LC_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3483_15 : ~halts (TM_from_str "1RB1LE_0RC0LC_1LD1RA_0LA---_1LB0LF_1LG1LD_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RC_1RD1LA_0RA---_1RB0RF_1RG1RD_0LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3483_16 : ~halts (TM_from_str "1RB1LE_0RC0LG_1RD1RA_0RE---_1LF0LA_1LB1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_1LD1LA_0LE---_1RF0RA_1RB1RG_1RA1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3483_17 : ~halts (TM_from_str "1RB1LE_0RC0RB_1LD0RA_0RA---_0LF0LG_1LG1LE_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LB_1RD0LA_0LA---_0RF0RG_1RG1RE_1LA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3483_18 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LD0RA_0LA---_0LF0LC_1LG0LC_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RD0LA_0RA---_0RF0RC_1RG0RC_0LC0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3483_19 : ~halts (TM_from_str "1RB1LE_0RC0RG_1LD0RF_1LA---_1LF1LA_0LA0LD_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LG_1RD0LF_1RA---_1RF1RA_0RA0RD_1RF0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3483_20 : ~halts (TM_from_str "1RB1LE_0RC1LA_1LD0RE_0LB0LB_0LA1RF_0RG0RD_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RA_1RD0LE_0RB0RB_0RA1LF_0LG0LD_---1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3483_21 : ~halts (TM_from_str "1RB1LE_0RC1LE_1RD1RB_1LA0RE_0LA0RF_1RG0LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RE_1LD1LB_1RA0LE_0RA0LF_1LG0RE_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3483_22 : ~halts (TM_from_str "1RB1LE_0RC1LF_1RD0RD_1RE0RG_0LB0LE_1RF1LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RF_1LD0LD_1LE0LG_0RB0RE_1LF1RA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3483_23 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD0LG_1LA0LF_0RF0LC_---0LA_0RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD0RG_1RA0RF_0LF0RC_---0RA_0LB1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3483_24 : ~halts (TM_from_str "1RB1LE_0RC1RB_1LD1LF_1LA1LD_0LD0LG_0RF1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1RD1RF_1RA1RD_0RD0RG_0LF1LB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
