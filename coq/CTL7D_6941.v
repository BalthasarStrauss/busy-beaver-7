(* CTL7D_6941.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6941) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6941_00 : ~halts (TM_from_str "1RB---_0LC0RE_0RE0LD_1LB0LG_1RF1LF_0RD0RG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_0LE0RD_1RB0RG_1LF1RF_0LD0LG_1LA0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6941_01 : ~halts (TM_from_str "1RB---_0LC0RF_1LD0LD_0RE0LF_1LB0RA_1RG0LF_0RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_1RD0RD_0LE0RF_1RB0LA_1LG0RF_0LE0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6941_02 : ~halts (TM_from_str "1RB---_0LC1RE_1RF1LD_1LA0RF_1LE0RB_1LF0LG_1LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1LE_1LF1RD_1RA0LF_1RE0LB_1RF0RG_1RD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6941_03 : ~halts (TM_from_str "1RB---_0RC0RB_1LD0LG_1RE1LB_0LF1RD_0LA1LF_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_1RD0RG_1LE1RB_0RF1LD_0RA1RF_1RG0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6941_04 : ~halts (TM_from_str "1RB---_0RC0RF_0RD0RG_1LD0LE_0LF1RE_1RA0LE_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_0LD0LG_1RD0RE_0RF1LE_1LA0RE_1RA0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6941_05 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0LA_0LE1RB_0LG0RA_1LE0RE_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LF_1RD0RA_0RE1LB_0RG0LA_1RE0LE_1LB0RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6941_06 : ~halts (TM_from_str "1RB---_0RC1RF_1RD0LA_1LE0LG_0LC0RB_1LD0RE_0LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_1LD0RA_1RE0RG_0RC0LB_1RD0LE_0RF1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6941_07 : ~halts (TM_from_str "1RB---_1LC0LB_0LD1LA_0RE1LB_1RF0RC_1RG0RG_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RB_0RD1RA_0LE1RB_1LF0LC_1LG0LG_0RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6941_08 : ~halts (TM_from_str "1RB---_1LC0RG_0LE1LD_1LC1RB_1RF0LD_0RF0RG_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_0RE1RD_1RC1LB_1LF0RD_0LF0LG_0LA1LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6941_09 : ~halts (TM_from_str "1RB---_1LC0RG_1RF0LD_0LE0RE_0LB1RA_1RD1RC_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LG_1LF0RD_0RE0LE_0RB1LA_1LD1LC_0LC0LA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6941_10 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_1LD0RB_0LF0RC_0LF1LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE1RA_1RD0LB_0RF0LC_0RF1RG_0RA0RG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6941_11 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_1LD0RB_1LA0RF_0LF1LG_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE1RA_1RD0LB_1RA0LF_0RF1RG_1RE0RG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6941_12 : ~halts (TM_from_str "1RB---_1LC1RD_0LE1LA_1LD0RB_1RB0LF_1RG1LG_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RE1RA_1RD0LB_1LB0RF_1LG1RG_0RE0RG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6941_13 : ~halts (TM_from_str "1RB---_1LC1RG_0LA0LD_1LE0RG_0LF0RC_1LG0LE_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LG_0RA0RD_1RE0LG_0RF0LC_1RG0RE_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6941_14 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RA_1RB0LE_1RD1LF_0LG0RB_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD1LA_1LB0RE_1LD1RF_0RG0LB_0LD0RG") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6941_15 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RG_0RE1LB_0RF1RG_1LG1RA_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD1LG_0LE1RB_0LF1LG_1RG1LA_1LD0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6941_16 : ~halts (TM_from_str "1RB---_1RC0LG_1RD0LF_1LE0RD_0RB1LC_1LE1LG_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RG_1LD0RF_1RE0LD_0LB1RC_1RE1RG_0RA1RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6941_17 : ~halts (TM_from_str "1RB---_1RC0RB_1RD0LE_1RE1LB_0LF1LG_0LA1LF_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1LD0RE_1LE1RB_0RF1RG_0RA1RF_1RG0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6941_18 : ~halts (TM_from_str "1RB---_1RC0RG_1RD0LF_0LE0RA_1LF1LC_1RF0LE_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1LD0RF_0RE0LA_1RF1RC_1LF0RE_1LE1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6941_19 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0LB_0LE0RF_1RF0LG_1LC0LB_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_0LD0RB_0RE0LF_1LF0RG_1RC0RB_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6941_20 : ~halts (TM_from_str "1RB---_1RC1RG_0LD0LF_1RD1LE_1LB0LC_1LE0RA_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_0RD0RF_1LD1RE_1RB0RC_1RE0LA_0LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6941_21 : ~halts (TM_from_str "1RB---_1RC1RG_1RD0RA_1LE0LD_0RC0LF_0LD0RA_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1LD0LA_1RE0RD_0LC0RF_0RD0LA_1LF1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6941_22 : ~halts (TM_from_str "1RB0LA_0LB0LC_1LD1LA_1RE---_1LF1RD_1LA0RG_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RB0RC_1RD1RA_1LE---_1RF1LD_1RA0LG_1RE1LF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6941_23 : ~halts (TM_from_str "1RB0LA_0RC---_1LD0RD_1LE0RA_1RG0RF_0RE0LC_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_1RD0LD_1RE0LA_1LG0LF_0LE0RC_1RA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6941_24 : ~halts (TM_from_str "1RB0LA_0RC0LD_1RD1RE_1LB1LF_1RF---_1RA0RG_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RD_1LD1LE_1RB1RF_1LF---_1LA0LG_0LB1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
