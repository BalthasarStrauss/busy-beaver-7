(* CTL7D_1116.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1116) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1116_00 : ~halts (TM_from_str "1RB1LE_1LC---_1RD1RC_1RE0RF_0LF0RA_1LG0LA_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_1LD1LC_1LE0LF_0RF0LA_1RG0RA_0RD0RC") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1116_01 : ~halts (TM_from_str "1RB1LE_1LC---_1RD1RC_1RE0RF_0LF0RA_1LG0LA_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_1LD1LC_1LE0LF_0RF0LA_1RG0RA_0RD1LD") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1116_02 : ~halts (TM_from_str "1RB1LE_1LC---_1RD1RC_1RE0RF_0LF0RA_1LG0LA_0LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_1LD1LC_1LE0LF_0RF0LA_1RG0RA_0RD1LG") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1116_03 : ~halts (TM_from_str "1RB1LE_1LC---_1RE1LD_0RE0LD_0LA1RF_1RG0RC_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_1LE1RD_0LE0RD_0RA1LF_1LG0LC_1LB0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1116_04 : ~halts (TM_from_str "1RB1LE_1LC---_1RE1RD_1RG0RC_1LF0LA_0RC0LA_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_1LE1LD_1LG0LC_1RF0RA_0LC0RA_0LB1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1116_05 : ~halts (TM_from_str "1RB1LE_1LC---_1RG0RD_0RA0LE_0LF0RD_0RB1LE_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_1LG0LD_0LA0RE_0RF0LD_0LB1RE_1RA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1116_06 : ~halts (TM_from_str "1RB1LE_1LC---_1RG0RD_0RA0LE_0LF0RD_0RB1LE_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC---_1LG0LD_0LA0RE_0RF0LD_0LB1RE_1RF0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1116_07 : ~halts (TM_from_str "1RB1LE_1LC0LA_0RD1RC_1LA1RD_---1LF_0LG0LA_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RA_0LD1LC_1RA1LD_---1RF_0RG0RA_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1116_08 : ~halts (TM_from_str "1RB1LE_1LC0LB_0RA0LD_1LB0RF_1RE0RC_1RD0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RB_0LA0RD_1RB0LF_1LE0LC_1LD0LG_0RB---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1116_09 : ~halts (TM_from_str "1RB1LE_1LC0LB_1RA0LD_0LB0LG_1RF1RE_0RB1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RB_1LA0RD_0RB0RG_1LF1LE_0LB1LA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1116_10 : ~halts (TM_from_str "1RB1LE_1LC0LB_1RD1LA_0RE0RC_1RG1RF_0RB---_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RB_1LD1RA_0LE0LC_1LG1LF_0LB---_1RB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1116_11 : ~halts (TM_from_str "1RB1LE_1LC0LB_1RG1RD_---0LA_1RF1LG_1LD1RC_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RB_1LG1LD_---0RA_1LF1RG_1RD1LC_0LB0LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1116_12 : ~halts (TM_from_str "1RB1LE_1LC0LC_0RD1RC_1LE0LF_1LA0LD_0LG1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RC_0LD1LC_1RE0RF_1RA0RD_0RG1RE_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1116_13 : ~halts (TM_from_str "1RB1LE_1LC0LC_1RA1RD_1RF0RB_1LD0LA_1LA0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RC_1LA1LD_1LF0LB_1RD0RA_1RA0LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1116_14 : ~halts (TM_from_str "1RB1LE_1LC0LD_1LA0RD_1RC1LD_1LF0LG_---1RA_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RD_1RA0LD_1LC1RD_1RF0RG_---1LA_0LC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1116_15 : ~halts (TM_from_str "1RB1LE_1LC0LD_1LB1RC_0LF1RE_0RC0LG_0RA1LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RD_1RB1LC_0RF1LE_0LC0RG_0LA1RD_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1116_16 : ~halts (TM_from_str "1RB1LE_1LC0LD_1RD0RB_0RE1LF_1LB1RE_1LG0LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RD_1LD0LB_0LE1RF_1RB1LE_1RG0RC_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1116_17 : ~halts (TM_from_str "1RB1LE_1LC0LD_1RF1LA_---1RA_1LC0LC_0RD0RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RD_1LF1RA_---1LA_1RC0RC_0LD0LG_0LA1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1116_18 : ~halts (TM_from_str "1RB1LE_1LC0LE_0RF1LD_0RA0LA_1LB1RG_---1RE_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RE_0LF1RD_0LA0RA_1RB1LG_---1LE_1RC1LC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1116_19 : ~halts (TM_from_str "1RB1LE_1LC0LE_1RA0LD_0LB1LF_1RC1RF_1LG0RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RE_1LA0RD_0RB1RF_1LC1LF_1RG0LE_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1116_20 : ~halts (TM_from_str "1RB1LE_1LC0LE_1RA1LD_0RA1RG_0LC1RF_0RD---_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RE_1LA1RD_0LA1LG_0RC1LF_0LD---_0LE0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1116_21 : ~halts (TM_from_str "1RB1LE_1LC0LE_1RG0LD_1LA0LG_---0RF_1RA1RF_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RE_1LG0RD_1RA0RG_---0LF_1LA1LF_1RD1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1116_22 : ~halts (TM_from_str "1RB1LE_1LC0LF_0RD1LB_---1RA_1RG1RD_1LB0RE_1RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RF_0LD1RB_---1LA_1LG1LD_1RB0LE_1LF1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1116_23 : ~halts (TM_from_str "1RB1LE_1LC0LF_1RA0LD_0LC0LB_0RC1RE_1RG1LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RF_1LA0RD_0RC0RB_0LC1LE_1LG1RA_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1116_24 : ~halts (TM_from_str "1RB1LE_1LC0LF_1RE1LD_1RE1LB_---0RF_0LD1RG_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RF_1LE1RD_1LE1RB_---0LF_0RD1LG_0RG1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
