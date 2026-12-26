(* CTL7D_1675.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1675) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1675_00 : ~halts (TM_from_str "1RB1RE_1LC1RB_1RA1LD_1LC0LG_0RC0LF_---0RC_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1LA1RD_1RC0RG_0LC0RF_---0LC_1RD1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1675_01 : ~halts (TM_from_str "1RB1RE_1LC1RB_1RD0LD_0RA0RE_1LF1RD_0LG---_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1LD0RD_0LA0LE_1RF1LD_0RG---_1RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1675_02 : ~halts (TM_from_str "1RB1RE_1LC1RB_1RE0LD_1LB1LG_1RF0RA_---1RA_0LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1LE0RD_1RB1RG_1LF0LA_---1LA_0RB0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1675_03 : ~halts (TM_from_str "1RB1RE_1LC1RB_1RE0LD_1LB1LG_1RF0RA_---1RA_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1LE0RD_1RB1RG_1LF0LA_---1LA_0RB0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1675_04 : ~halts (TM_from_str "1RB1RE_1LC1RB_1RE0LD_1LB1LG_1RF0RA_---1RA_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1LE0RD_1RB1RG_1LF0LA_---1LA_1LD0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1675_05 : ~halts (TM_from_str "1RB1RE_1LC1RB_1RF1LD_0LE1LG_1LC0LE_---0RB_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1LF1RD_0RE1RG_1RC0RE_---0LB_0RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1675_06 : ~halts (TM_from_str "1RB1RE_1LC1RC_0LF0LD_0LE1LC_1RA1LG_1LE0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LC_0RF0RD_0RE1RC_1LA1RG_1RE0RF_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1675_07 : ~halts (TM_from_str "1RB1RE_1LC1RC_0RF0LD_1LE1LB_1RA1LG_0RA1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LC_0LF0RD_1RE1RB_1LA1RG_0LA1LF_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1675_08 : ~halts (TM_from_str "1RB1RE_1LC1RC_0RF0LD_1LE1LB_1RA1LG_0RA1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LC_0LF0RD_1RE1RB_1LA1RG_0LA1LF_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1675_09 : ~halts (TM_from_str "1RB1RE_1LC1RC_1LE1LD_1LB0LC_1RF0RA_---1RG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LC_1RE1RD_1RB0RC_1LF0LA_---1LG_1LA0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1675_10 : ~halts (TM_from_str "1RB1RE_1LC1RC_1RA0LD_1LC0LF_0RC1RG_1LD1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LC_1LA0RD_1RC0RF_0LC1LG_1RD1RD_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1675_11 : ~halts (TM_from_str "1RB1RE_1LC1RC_1RA0LD_1LC0LF_1LC0RG_1RC1LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LC_1LA0RD_1RC0RF_1RC0LG_1LC1RD_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1675_12 : ~halts (TM_from_str "1RB1RE_1LC1RC_1RA0LD_1LC0LF_1RC1RG_1LD1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LC_1LA0RD_1RC0RF_1LC1LG_1RD1RD_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1675_13 : ~halts (TM_from_str "1RB1RE_1LC1RC_1RA0LD_1RC0LG_1RF---_0RC1LB_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LC_1LA0RD_1LC0RG_1LF---_0LC1RB_1LE1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1675_14 : ~halts (TM_from_str "1RB1RE_1LC1RC_1RF0LD_1LE1LG_0RB0LC_0LF0RA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LC_1LF0RD_1RE1RG_0LB0RC_0RF0LA_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1675_15 : ~halts (TM_from_str "1RB1RE_1LC1RD_---0RD_0RG1LE_1LF0LC_0LD1LE_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_---0LD_0LG1RE_1RF0RC_0RD1RE_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1675_16 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LA1RD_0RB1LE_1LG0LF_1RD0LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_0RA1LD_0LB1RE_1RG0RF_1LD0RD_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1675_17 : ~halts (TM_from_str "1RB1RE_1LC1RD_0LC0LD_1LE1LD_1RA0RF_0RG0RB_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_0RC0RD_1RE1RD_1LA0LF_0LG0LB_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1675_18 : ~halts (TM_from_str "1RB1RE_1LC1RD_0RA1LD_1LB0LF_1RG1RD_1RF0LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_0LA1RD_1RB0RF_1LG1LD_1LF0RB_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1675_19 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LA0LC_0RA1RG_1RF1LD_1LC1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RA0RC_0LA1LG_1LF1RD_1RC1RF_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1675_20 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LA0LD_1LE0LA_0RA0LF_1LF0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RA0RD_1RE0RA_0LA0RF_1RF0RG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1675_21 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LA0LD_1LE0LA_0RA0LF_1LG0LB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RA0RD_1RE0RA_0LA0RF_1RG0RB_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1675_22 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LA0RC_0RE---_1RF0RF_1LG0LC_0LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RA0LC_0LE---_1LF0LF_1RG0RC_0RG0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1675_23 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LB1LA_0RG0LC_1RF1LE_---1LB_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RB1RA_0LG0RC_1LF1RE_---1RB_0LA0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1675_24 : ~halts (TM_from_str "1RB1RE_1LC1RD_1LC1LA_0RG0LC_1RF1LE_---1LB_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1RC1RA_0LG0RC_1LF1RE_---1RB_0LA0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
