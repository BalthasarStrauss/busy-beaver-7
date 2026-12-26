(* CTL7D_1779.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1779) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1779_00 : ~halts (TM_from_str "1RB1RF_0LB1LC_1RD0LA_1LB1RE_1RC0LD_0RG---_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RB1RC_1LD0RA_1RB1LE_1LC0RD_0LG---_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1779_01 : ~halts (TM_from_str "1RB1RF_0LB1LC_1RD0LA_1LB1RE_1RC1RC_0RG---_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RB1RC_1LD0RA_1RB1LE_1LC1LC_0LG---_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1779_02 : ~halts (TM_from_str "1RB1RF_0LB1LC_1RD0LA_1LE1RE_1RC1LC_0RG---_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RB1RC_1LD0RA_1RE1LE_1LC1RC_0LG---_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1779_03 : ~halts (TM_from_str "1RB1RF_0LB1RC_1LD0LC_1RF0LE_1LC1LB_1RG0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RB1LC_1RD0RC_1LF0RE_1RC1RB_1LG0LD_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1779_04 : ~halts (TM_from_str "1RB1RF_0LB1RC_1LD0LC_1RF0LE_1LC1LC_1RG0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RB1LC_1RD0RC_1LF0RE_1RC1RC_1LG0LD_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1779_05 : ~halts (TM_from_str "1RB1RF_0LB1RC_1RD---_1LE0RF_1RA1LD_1LE0LG_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RB1LC_1LD---_1RE0LF_1LA1RD_1RE0RG_0RE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1779_06 : ~halts (TM_from_str "1RB1RF_0LB1RC_1RD0RE_0LE0RG_1RA1LF_1LE0LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RB1LC_1LD0LE_0RE0LG_1LA1RF_1RE0RC_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1779_07 : ~halts (TM_from_str "1RB1RF_0LB1RC_1RD0RE_0LE1RG_1RA1LF_1LE0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RB1LC_1LD0LE_0RE1LG_1LA1RF_1RE0RC_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1779_08 : ~halts (TM_from_str "1RB1RF_0LC---_0LD1LC_1LE1LD_0RA0LC_0RE1RG_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_0RD1RC_1RE1RD_0LA0RC_0LE1LG_1RD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1779_09 : ~halts (TM_from_str "1RB1RF_0LC---_0LD1LC_1LE1LD_0RA0LG_0RE1RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_0RD1RC_1RE1RD_0LA0RG_0LE1LA_1RD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1779_10 : ~halts (TM_from_str "1RB1RF_0LC---_0LG1LD_1RE1LG_0RF1RE_1RA0RG_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_0RG1RD_1LE1RG_0LF1LE_1LA0LG_0RD1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1779_11 : ~halts (TM_from_str "1RB1RF_0LC---_0RF1LD_1LE0LD_0LC1LE_1RG0RG_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_0LF1RD_1RE0RD_0RC1RE_1LG0LG_1LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1779_12 : ~halts (TM_from_str "1RB1RF_0LC---_0RF1RD_1LE1RC_1LF0LF_1LG0RD_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_0LF1LD_1RE1LC_1RF0RF_1RG0LD_1LA0RG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1779_13 : ~halts (TM_from_str "1RB1RF_0LC---_1LD0LC_1RE0RF_1RA1RF_0RD0LG_0LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1RD0RC_1LE0LF_1LA1LF_0LD0RG_0RG1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1779_14 : ~halts (TM_from_str "1RB1RF_0LC---_1LD0LC_1RE0RF_1RA1RF_0RD0LG_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1RD0RC_1LE0LF_1LA1LF_0LD0RG_1RA1RC") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1779_15 : ~halts (TM_from_str "1RB1RF_0LC---_1LD1RC_0LE0LC_0RF1RA_1LG1RE_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1RD1LC_0RE0RC_0LF1LA_1RG1LE_1RE0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1779_16 : ~halts (TM_from_str "1RB1RF_0LC---_1LE0LD_0RB1LE_1RA1LC_0RG1RA_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1RE0RD_0LB1RE_1LA1RC_0LG1LA_1LD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1779_17 : ~halts (TM_from_str "1RB1RF_0LC---_1LE0LD_1LE1LE_1RA1LC_0RG1RA_1RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1RE0RD_1RE1RE_1LA1RC_0LG1LA_1LD0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1779_18 : ~halts (TM_from_str "1RB1RF_0LC---_1LE0RD_1RC0RF_1LD1LC_0RA0LG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1RE0LD_1LC0LF_1RD1RC_0LA0RG_1RE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1779_19 : ~halts (TM_from_str "1RB1RF_0LC---_1LE1LD_0LC1LC_0RA0LG_0RE1RA_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1RE1RD_0RC1RC_0LA0RG_0LE1LA_1RD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1779_20 : ~halts (TM_from_str "1RB1RF_0LC---_1LF1LD_1LE1LC_0RA0LC_1RE1LG_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1RF1RD_1RE1RC_0LA0RC_1LE1RG_1RD0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1779_21 : ~halts (TM_from_str "1RB1RF_0LC---_1LG1LD_1RE1LC_1RA0LA_0RE1RF_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1RG1RD_1LE1RC_1LA0RA_0LE1LF_0LE0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1779_22 : ~halts (TM_from_str "1RB1RF_0LC---_1RE1LD_1LC1LG_1LC1RA_0RA1RE_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1LE1RD_1RC1RG_1RC1LA_0LA1LE_0RD0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1779_23 : ~halts (TM_from_str "1RB1RF_0LC---_1RE1LD_1LE0LB_0RF1LC_0LG0RA_1RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1LE1RD_1RE0RB_0LF1RC_0RG0LA_1LD1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1779_24 : ~halts (TM_from_str "1RB1RF_0LC---_1RE1LD_1LE0LC_0RF0LC_1RD1RG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC---_1LE1RD_1RE0RC_0LF0RC_1LD1LG_1LA0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
