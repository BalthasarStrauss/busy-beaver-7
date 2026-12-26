(* CTL7D_1242.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1242) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1242_00 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD0LE_1LE0RE_0LB1RG_0LA0RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_0LD0RE_1RE0LE_0RB1LG_0RA0LD_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1242_01 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD0RB_1LE0RE_0LB0RG_0LA0RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_0LD0LB_1RE0LE_0RB0LG_0RA0LD_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1242_02 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD0RB_1LE0RE_0LB1RG_0LA0RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_0LD0LB_1RE0LE_0RB1LG_0RA0LD_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1242_03 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD1RC_1LE0RB_1LA0RD_1LG0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_0LD1LC_1RE0LB_1RA0LD_1RG0RA_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1242_04 : ~halts (TM_from_str "1RB1LF_1RC0LF_1LD0RE_---1LC_1LF0RB_1RG0LA_1RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_1RD0LE_---1RC_1RF0LB_1LG0RA_1LE1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1242_05 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD---_1RE0RG_1LA0RF_1RD0LB_0LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_1LD---_1LE0LG_1RA0LF_1LD0RB_0RC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1242_06 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD0LA_1RE0RC_1LC---_1LA1LG_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_1LD0RA_1LE0LC_1RC---_1RA1RG_0RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1242_07 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD0LA_1RE0RC_1LC---_1LA1LG_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_1LD0RA_1LE0LC_1RC---_1RA1RG_0RE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1242_08 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD0LA_1RE0RC_1LC---_1RF1LG_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_1LD0RA_1LE0LC_1RC---_1LF1RG_1LD1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1242_09 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD1LC_1RE1RA_1LB1LE_1RG0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_1LD1RC_1LE1LA_1RB1RE_1LG0RA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1242_10 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD1RA_1RE0RE_0RF---_0LG0LA_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_1LD1LA_1LE0LE_0LF---_0RG0RA_1RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1242_11 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD1RE_0LC1RB_1LB0RG_1LB0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_1LD1LE_0RC1LB_1RB0LG_1RB0RA_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1242_12 : ~halts (TM_from_str "1RB1LF_1RC0LF_1RD1RF_1RE0RE_0RF---_0LG0LA_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_1LD1LF_1LE0LE_0LF---_0RG0RA_1RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1242_13 : ~halts (TM_from_str "1RB1LF_1RC0LG_0RD---_1RE0LB_1LA1RA_0LE0LD_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_0LD---_1LE0RB_1RA1LA_0RE0RD_1LE1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1242_14 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD0RD_1RF0LE_1RB0LF_1RC1LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD0LD_1LF0RE_1LB0RF_1LC1RA_---1RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1242_15 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD0RF_0LA1LE_1LD1LB_1RC0RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD0LF_0RA1RE_1RD1RB_1LC0LD_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1242_16 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD1RA_1LE0LD_0LF1LC_1RF0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD1LA_1RE0RD_0RF1RC_1LF0LB_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1242_17 : ~halts (TM_from_str "1RB1LF_1RC0LG_1LD1RA_1RE0LD_0LA0RB_1LE1LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_1RD1LA_1LE0RD_0RA0LB_1RE1RC_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1242_18 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD0LA_1RE0RC_0LC1RG_1LA1LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_1LD0RA_1LE0LC_0RC1LG_1RA1RC_---1LE") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1242_19 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD0RE_1LE---_0RA0LA_1RG0RB_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_1LD0LE_1RE---_0LA0RA_1LG0LB_0RB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1242_20 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD0RF_1RE---_0LF0RC_1RA1LA_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_1LD0LF_1LE---_0RF0LC_1LA1RA_1RB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1242_21 : ~halts (TM_from_str "1RB1LF_1RC0RA_0LD0RG_1RE1LD_0LB0LA_1RB0LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_0RD0LG_1LE1RD_0RB0RA_1LB0RC_1RE---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1242_22 : ~halts (TM_from_str "1RB1LF_1RC0RA_0LD1LE_1LA1RE_1LC0RB_1LG---_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_0RD1RE_1RA1LE_1RC0LB_1RG---_0RE0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1242_23 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD0RA_1RE0LF_0RF---_0LG1RA_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD0LA_1LE0RF_0LF---_0RG1LA_1RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1242_24 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD0RA_1RE0LF_0RF---_0LG1RB_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD0LA_1LE0RF_0LF---_0RG1LB_1RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
