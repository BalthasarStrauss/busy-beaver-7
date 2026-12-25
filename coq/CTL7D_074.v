(* CTL7D_074.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 74) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_00 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LF0LD_0LE1LD_1LA0RB_1LC0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RF0RD_0RE1RD_1RA0LB_1RC0RG_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_074_01 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RA0LD_1LA0LA_0RC---_1LG1RE_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1LA0RD_1RA0RA_0LC---_1RG1LE_0LC0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_074_02 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RA0LD_1LA0LA_0RC---_1LG1RG_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1LA0RD_1RA0RA_0LC---_1RG1LG_0LC0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_03 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RA1LD_0LC0LC_1RA1RC_---1LG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1LA1RD_0RC0RC_1LA1LC_---1RG_0RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_04 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RA1LD_1RC0LC_1RA1RC_---1LG_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1LA1RD_1LC0RC_1LA1LC_---1RG_0RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_074_05 : ~halts (TM_from_str "1RB0LF_1LC0RF_---1RD_1LE0LD_1RC0RB_1RG1RB_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_---1LD_1RE0RD_1LC0LB_1LG1LB_1RA1LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_074_06 : ~halts (TM_from_str "1RB0LF_1LC0RF_1RE1LD_0LB0LG_0RB0RA_1LD1RE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_1LE1RD_0RB0RG_0LB0LA_1RD1LE_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_07 : ~halts (TM_from_str "1RB0LF_1LC0RG_---0LD_0LE0LA_0RF1LD_0RA0LC_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_---0RD_0RE0RA_0LF1RD_0LA0RC_1LB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_08 : ~halts (TM_from_str "1RB0LF_1LC0RG_---0LD_0LE0LA_0RF1LD_0RG0LC_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_---0RD_0RE0RA_0LF1RD_0LG0RC_1LB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_09 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LA1RD_0RC0LE_1LD1RC_0LD---_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1RA1LD_0LC0RE_1RD1LC_0RD---_1LB0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_10 : ~halts (TM_from_str "1RB0LF_1LC1LA_1RD0LB_1RA0RE_1RF---_0RD0LG_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RA_1LD0RB_1LA0LE_1LF---_0LD0RG_1LC1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_11 : ~halts (TM_from_str "1RB0LF_1LC1LB_1LE0RD_0RG1RC_0LA0LF_1LE---_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RB_1RE0LD_0LG1LC_0RA0RF_1RE---_1RA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_12 : ~halts (TM_from_str "1RB0LF_1LC1LB_1LE0RD_1RA1RC_0LA0LC_1LE0RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RB_1RE0LD_1LA1LC_0RA0RC_1RE0LG_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_13 : ~halts (TM_from_str "1RB0LF_1LC1LF_0RD0LB_1RE1RC_1RB0RG_1LA0RC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RF_0LD0RB_1LE1LC_1LB0LG_1RA0LC_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_14 : ~halts (TM_from_str "1RB0LF_1LC1RB_0LD0RD_1LA0LE_0RF---_1RG0LF_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_0RD0LD_1RA0RE_0LF---_1LG0RF_0RG0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_15 : ~halts (TM_from_str "1RB0LF_1LC1RD_0RB0LD_0RE0LG_1LF1RE_1LC1LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_0LB0RD_0LE0RG_1RF1LE_1RC1RA_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_16 : ~halts (TM_from_str "1RB0LF_1LC1RD_0RB0LD_0RE1LG_1LF1RE_1LC1LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_0LB0RD_0LE1RG_1RF1LE_1RC1RA_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_17 : ~halts (TM_from_str "1RB0LF_1LC1RD_0RE1LA_1LE0RC_1RF1LE_0RB0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_0LE1RA_1RE0LC_1LF1RE_0LB0RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_18 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LE1LA_1LG1RE_1RF0RA_1LC0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1RE1RA_1RG1LE_1LF0LA_1RC0LD_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_19 : ~halts (TM_from_str "1RB0LF_1LC1RE_---0RD_1LA1LD_0RG1RB_1RA0LD_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_---0LD_1RA1RD_0LG1LB_1LA0RD_1RB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_20 : ~halts (TM_from_str "1RB0LF_1LC1RE_---0RD_1LA1LD_0RG1RB_1RG0LD_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_---0LD_1RA1RD_0LG1LB_1LG0RD_1RB0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_21 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LD1LD_1LE---_0RA1LG_1LA1RG_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0RD1RD_1RE---_0LA1RG_1RA1LG_0LB0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_22 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LA1LD_1LB1LD_0RB1RA_0LB1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RA1RD_1RB1RD_0LB1LA_0RB1RG_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_074_23 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LD0LD_0RE0LA_0RB0RA_1RE0LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RD0RD_0LE0RA_0LB0LA_1LE0RG_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_074_24 : ~halts (TM_from_str "1RB0LF_1LC1RG_---0LD_1LE0LE_0RA1LC_0RG1LG_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_---0RD_1RE0RE_0LA1RC_0LG1RG_1RA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
