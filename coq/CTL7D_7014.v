(* CTL7D_7014.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 7014) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7014_00 : ~halts (TM_from_str "1RB1LE_1LC0LA_0LG0LD_1RE0RA_0RF1LC_1LB1RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC0RA_0RG0RD_1LE0LA_0LF1RC_1RB1LF_---1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7014_01 : ~halts (TM_from_str "1RB1LE_1LC1RA_0LD1LB_1RA0LB_---0RF_0RA1RG_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LA_0RD1RB_1LA0RB_---0LF_0LA1LG_0RD0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7014_02 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD0LD_0LE0RE_1LA0LG_1LC0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_0LD0RD_0RE0LE_1RA0RG_1RC0LA_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7014_03 : ~halts (TM_from_str "1RB1LG_0LC1RG_1LA1RD_0LE0RE_---1RF_1RC0RA_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC1LG_1RA1LD_0RE0LE_---1LF_1LC0LA_0RA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7014_04 : ~halts (TM_from_str "1RB1LG_1LC0LA_1RE0LD_0LC---_0RE1RF_1LA0LC_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_1LE0RD_0RC---_0LE1LF_1RA0RC_1LB0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7014_05 : ~halts (TM_from_str "1RB1LG_1LC0LE_1LG1RD_---1LB_0LF0RF_0RB0RA_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_1RG1LD_---1RB_0RF0LF_0LB0LA_1LF1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7014_06 : ~halts (TM_from_str "1RB1RA_0RC1RD_0RD1LC_1LD1LE_1RF0LE_1RG0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1LD_0LD1RC_1RD1RE_1LF0RE_1LG0LA_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7014_07 : ~halts (TM_from_str "1RB1RA_1LB1LC_0RD1RE_1RA1LD_0LG0RF_---0RG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_0LD1LE_1LA1RD_0RG0LF_---0LG_0LB0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7014_08 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RA1RD_0LF0RE_---0RF_0RB0LG_1RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LA1LD_0RF0LE_---0LF_0LB0RG_1LD1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7014_09 : ~halts (TM_from_str "1RB1RA_1LB1LC_1RA1RD_0LF0RE_0RG0RF_0RB1LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RB1RC_1LA1LD_0RF0LE_0LG0LF_0LB1RE_---0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7014_10 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RA0LD_0LE1RF_1LC0LF_0LG0LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0LA0RD_0RE1LF_1RC0RF_0RG0RB_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7014_11 : ~halts (TM_from_str "1RB1RA_1LC0RD_0LF1LD_1LE1LC_1RF0RA_---1RG_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_0RF1RD_1RE1RC_1LF0LA_---1LG_0RC0RE") (RWL_mod_FAR 40000 20000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7014_12 : ~halts (TM_from_str "1RB1RB_0RC0LB_1LD0RE_1LE0RB_1RC0LF_0RA0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0RB_1RD0LE_1RE0LB_1LC0RF_0LA0RG_1RF---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7014_13 : ~halts (TM_from_str "1RB1RB_1RC0RA_0LD1LG_1LE1LD_1RF0LC_0RA1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LA_0RD1RG_1RE1RD_1LF0RC_0LA1LF_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7014_14 : ~halts (TM_from_str "1RB1RC_0RC---_1LD1RE_1LA0LG_0RA0RF_1LC0RE_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1RD1LE_1RA0RG_0LA0LF_1RC0LE_0RA1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_7014_15 : ~halts (TM_from_str "1RB1RC_1LC0LF_1LD1RD_0LA1RE_1LB0RA_---0LG_0LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC0RF_1RD1LD_0RA1LE_1RB0LA_---0RG_0RE1LG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7014_16 : ~halts (TM_from_str "1RB1RD_1RC0LA_1LC1LA_1RB0RE_---0RF_0RC0LG_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RA_1RC1RA_1LB0LE_---0LF_0LC0RG_0RG1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7014_17 : ~halts (TM_from_str "1RB1RD_1RC0LG_1LC1LA_---0RE_0RG0RF_0RC0LE_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0RG_1RC1RA_---0LE_0LG0LF_0LC0RE_0RC1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7014_18 : ~halts (TM_from_str "1RB1RD_1RC0RE_1LC1LD_1RG1RB_---0RF_0RC0LC_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LE_1RC1RD_1LG1LB_---0LF_0LC0RC_0RD0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7014_19 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LC1LA_---0RE_---0RF_0RC0LG_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RC1RA_---0LE_---0LF_0LC0RG_0RG1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7014_20 : ~halts (TM_from_str "1RB1RD_1RC1RB_1LC1LA_0RG1RE_---0LF_0LG0RD_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LB_1RC1RA_0LG1LE_---0RF_0RG0LD_0LC0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7014_21 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RF0LD_1RE0LC_0RD---_0RB0RG_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1LF0RD_1LE0RC_0LD---_0LB0LG_1RA0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7014_22 : ~halts (TM_from_str "1RB1RE_1RC0RB_0LD0RA_0LF0RE_1LF---_1RG0LC_1RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LB_0RD0LA_0RF0LE_1RF---_1LG0RC_1LF1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_7014_23 : ~halts (TM_from_str "1RB1RF_0RC0LE_1LD0RA_1LB1LG_0LB0LC_0RD1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RE_1RD0LA_1RB1RG_0RB0RC_0LD1LA_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_7014_24 : ~halts (TM_from_str "1RB1RF_1LC---_0RE1LD_1LE0LF_0RA1RC_1RE1LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC---_0LE1RD_1RE0RF_0LA1LC_1LE1RG_1RF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
