(* CTL7D_6781.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6781) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6781_00 : ~halts (TM_from_str "1RB0RF_1LC0LA_1RE0LD_0LC0LB_1RB0RF_1RC0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RA_1LE0RD_0RC0RB_1LB0LF_1LC0LG_1LF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6781_01 : ~halts (TM_from_str "1RB0RF_1LC1LE_1RA0LD_1LA1LG_---0RF_0RC1RC_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_1LA0RD_1RA1RG_---0LF_0LC1LC_0RD1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6781_02 : ~halts (TM_from_str "1RB0RF_1LC1RB_0LD1LC_1RE0LF_1RA0RG_1RD1LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LB_0RD1RC_1LE0RF_1LA0LG_1LD1RE_---0RB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6781_03 : ~halts (TM_from_str "1RB0RF_1LC1RD_---0LD_1LE0RA_1LF1LG_0RB0LA_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LD_---0RD_1RE0LA_1RF1RG_0LB0RA_0RE0LA") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6781_04 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD0RD_1LE1RA_1LC0LF_1RG0LE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1LD0LD_1RE1LA_1RC0RF_1LG0RE_0RC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6781_05 : ~halts (TM_from_str "1RB0RF_1RC0RB_1RD1LA_1LE1LB_0LA1LE_---0LG_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LB_1LD1RA_1RE1RB_0RA1RE_---0RG_1RG0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6781_06 : ~halts (TM_from_str "1RB0RF_1RC1LD_1LC0LD_1RA0RE_1LD0LD_---0RG_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RD_1RC0RD_1LA0LE_1RD0RD_---0LG_0LC0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6781_07 : ~halts (TM_from_str "1RB0RF_1RC1RE_1LD0LD_1RA1LE_0RC1RF_0RD0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LE_1RD0RD_1LA1RE_0LC1LF_0LD0RG_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6781_08 : ~halts (TM_from_str "1RB0RG_0LC---_0RA0LD_1RE0LA_1LE0LF_1RG1LD_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_0LA0RD_1LE0RA_1RE0RF_1LG1RD_0LG1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6781_09 : ~halts (TM_from_str "1RB0RG_0LC0LA_---1LD_1LE1LD_1RF0LB_0RG1RF_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RA_---1RD_1RE1RD_1LF0RB_0LG1LF_1LA1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6781_10 : ~halts (TM_from_str "1RB0RG_0LC0LA_1LD1LC_1RE0LB_0RG1RF_---1RE_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RA_1RD1RC_1LE0RB_0LG1LF_---1LE_1RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6781_11 : ~halts (TM_from_str "1RB0RG_0LC0LA_1LD1LC_1RE0LB_0RG1RF_---1RE_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RA_1RD1RC_1LE0RB_0LG1LF_---1LE_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6781_12 : ~halts (TM_from_str "1RB0RG_0LC0RA_---1LD_0LE1RA_1LF1LB_1RD0LD_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LA_---1RD_0RE1LA_1RF1RB_1LD0RD_1RD0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6781_13 : ~halts (TM_from_str "1RB0RG_0LC0RD_0RF0RD_1LE1RF_0LB1LA_1RA1RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LD_0LF0LD_1RE1LF_0RB1RA_1LA1LD_---1RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6781_14 : ~halts (TM_from_str "1RB0RG_0LC1LA_1LD1LC_1RE0LB_0RG1RF_---1RE_1LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RA_1RD1RC_1LE0RB_0LG1LF_---1LE_1RG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6781_15 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LC1LD_1RB0LD_1RD1RF_1RA1RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LE_1RC1RD_1LB0RD_1LD1LF_1LA1LD_---0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6781_16 : ~halts (TM_from_str "1RB0RG_0RC1LA_1RD---_1LE1LD_1LF1RE_1RA0LD_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RA_1LD---_1RE1RD_1RF1LE_1LA0RD_0LF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6781_17 : ~halts (TM_from_str "1RB0RG_0RC1LE_1RD1LF_1RE1RB_1LF0LC_1RA1LD_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RE_1LD1RF_1LE1LB_1RF0RC_1LA1RD_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6781_18 : ~halts (TM_from_str "1RB0RG_1LB0LC_1RD1LB_1RE0LD_1RF0LF_1RA0RD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB0RC_1LD1RB_1LE0RD_1LF0RF_1LA0LD_0RF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6781_19 : ~halts (TM_from_str "1RB0RG_1LB1LC_1RD---_1LF1RE_1LE0RD_0LA0LF_0LG1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB1RC_1LD---_1RF1LE_1RE0LD_0RA0RF_0RG1RF") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6781_20 : ~halts (TM_from_str "1RB0RG_1LC---_0LD1LC_1LE0LG_1RF1LC_1RA0RF_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_0RD1RC_1RE0RG_1LF1RC_1LA0LF_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6781_21 : ~halts (TM_from_str "1RB0RG_1LC0RE_1LD0LB_1RB0LC_1RG1RF_0LG---_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1RD0RB_1LB0RC_1LG1LF_0RG---_1LA0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6781_22 : ~halts (TM_from_str "1RB0RG_1LC1LA_---1RD_1LE1LD_1RF0LB_1LA1RF_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RA_---1LD_1RE1RD_1LF0RB_1RA1LF_1RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6781_23 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RE0LD_1LB1LD_0RA1RF_---0RA_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LB_0LE0RD_1RB1RD_0LA1LF_---0LA_0LE1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6781_24 : ~halts (TM_from_str "1RB0RG_1LC1RC_1RD0LC_1RE0LF_0RA0RB_0LD1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_1LD0RC_1LE0RF_0LA0LB_0RD1RF_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
