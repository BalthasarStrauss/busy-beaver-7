(* CTL7D_6711.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6711) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6711_00 : ~halts (TM_from_str "1RB1LC_1RC0RB_0LD0RA_1LG1LE_1RD0LF_1LA0LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LB_0RD0LA_1RG1RE_1LD0RF_1RA0RB_---1RC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6711_01 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD1LA_0LA0LE_1LC1RF_1RG0RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RD1RA_0RA0RE_1RC1LF_1LG0LB_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6711_02 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LE0LD_0LC1LC_0RB0LG_1RA1RF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LF_1RE0RD_0RC1RC_0LB0RG_1LA1LF_---0LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6711_03 : ~halts (TM_from_str "1RB1LD_1RC---_0LA0RC_0LF0LE_0RB0LD_0RG1LA_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0RA0LC_0RF0RE_0LB0RD_0LG1RA_1LG1RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6711_04 : ~halts (TM_from_str "1RB1LD_1RC0RD_1LA1LC_1RE0LC_1RF1LE_0LD0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LD_1RA1RC_1LE0RC_1LF1RE_0RD0LG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6711_05 : ~halts (TM_from_str "1RB1LE_0RC1RG_1LD0RD_0RA0LF_0LD---_1LC1LA_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LG_1RD0LD_0LA0RF_0RD---_1RC1RA_0LD1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6711_06 : ~halts (TM_from_str "1RB1LE_1LC0RD_1LG1LA_1LB1RE_1RF0LB_0LC0RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LD_1RG1RA_1RB1LE_1LF0RB_0RC0LE_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6711_07 : ~halts (TM_from_str "1RB1LE_1LC0RE_---0LD_1LA1LD_1RF0LD_1RG1LF_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0LE_---0RD_1RA1RD_1LF0RD_1LG1RF_0RC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6711_08 : ~halts (TM_from_str "1RB1LF_0LC0LA_1LE0RD_1LB0RC_1RD0LE_---0LG_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RA_1RE0LD_1RB0LC_1LD0RE_---0RG_0LB0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6711_09 : ~halts (TM_from_str "1RB1LF_0LC0LA_1LE0RD_1LB0RC_1RD0LE_---0LG_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RA_1RE0LD_1RB0LC_1LD0RE_---0RG_1RE0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6711_10 : ~halts (TM_from_str "1RB1LF_0LC0RE_---1LD_1LA1LE_1RG1RB_0LG1LB_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0LE_---1RD_1RA1RE_1LG1LB_0RG1RB_0RD1LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6711_11 : ~halts (TM_from_str "1RB1LF_1LC0RF_1LD1LD_0LE0LA_1LA1LC_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LF_1RD1RD_0RE0RA_1RA1RC_1LG0RC_---0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6711_12 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD1LA_1RE0LC_1LC0RE_1RA0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1LD1RA_1LE0RC_1RC0LE_1LA0RE_1LD---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6711_13 : ~halts (TM_from_str "1RB1LF_1RC1RE_0RD---_1RE0LE_1LD0LF_1LE0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_0LD---_1LE0RE_1RD0RF_1RE0LG_1LF1LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6711_14 : ~halts (TM_from_str "1RB1LG_0RC0LC_1RD0LE_1LB1RF_1RB0LA_---0RC_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RC_1LD0RE_1RB1LF_1LB0RA_---0LC_1RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6711_15 : ~halts (TM_from_str "1RB1LG_0RC0RA_0RD0RC_1RE0LE_1LF---_1LF0RA_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LA_0LD0LC_1LE0RE_1RF---_1RF0LA_0RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6711_16 : ~halts (TM_from_str "1RB1LG_1RC0RA_0RD0LA_1LE1RE_1RF---_1RB1LF_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LA_0LD0RA_1RE1LE_1LF---_1LB1RF_0RA0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6711_17 : ~halts (TM_from_str "1RB1LG_1RC0RF_1RD---_1LE0LE_1LA0LD_1RA1LF_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1LD---_1RE0RE_1RA0RD_1LA1RF_1LF0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6711_18 : ~halts (TM_from_str "1RB1RA_0LC---_0RE0LD_1LC0LF_1RF1LB_1LG1RC_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC---_0LE0RD_1RC0RF_1LF1RB_1RG1LC_1LA1RF") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6711_19 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LF0LD_0LE0LA_0RB1LE_0LG1RE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1RF0RD_0RE0RA_0LB1RE_0RG1LE_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6711_20 : ~halts (TM_from_str "1RB1RA_1LC0RF_0RA1LD_1LE0LG_0LC0RC_0RA0LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_0LA1RD_1RE0RG_0RC0LC_0LA0RF_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6711_21 : ~halts (TM_from_str "1RB1RA_1LC0RG_0RA1LD_1LE1LF_1RD0RC_---0LC_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_0LA1RD_1RE1RF_1LD0LC_---0RC_0LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6711_22 : ~halts (TM_from_str "1RB1RA_1LC1RC_0RA0RD_1RF0LE_1RD0LD_1LD0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LC_0LA0LD_1LF0RE_1LD0RD_1RD0LG_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6711_23 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD0LD_1RB0LE_0LC0LB_1RG---_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD0RD_1LB0RE_0RC0RB_1LG---_0LA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6711_24 : ~halts (TM_from_str "1RB1RA_1RC1RF_0LD---_1LF0RE_1LC0RF_1LG1RD_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LF_0RD---_1RF0LE_1RC0LF_1RG1LD_0LA0RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
