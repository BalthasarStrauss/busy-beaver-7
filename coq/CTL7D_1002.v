(* CTL7D_1002.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1002) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1002_00 : ~halts (TM_from_str "1RB1LD_0RC1RC_1LD0RB_1LE0LG_0RD0LF_1RE---_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LC_1RD0LB_1RE0RG_0LD0RF_1LE---_1RA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1002_01 : ~halts (TM_from_str "1RB1LD_0RC1RD_1LA0LD_0LE0RE_1RF0LF_1RC1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LD_1RA0RD_0RE0LE_1LF0RF_1LC1RG_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1002_02 : ~halts (TM_from_str "1RB1LD_0RC1RD_1LA0LE_1LC1RF_0RA1LE_0RG1RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LD_1RA0RE_1RC1LF_0LA1RE_0LG1LB_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1002_03 : ~halts (TM_from_str "1RB1LD_0RC1RD_1LA0LF_1LE1RF_---1LC_1LC0RG_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LD_1RA0RF_1RE1LF_---1RC_1RC0LG_1LB1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1002_04 : ~halts (TM_from_str "1RB1LD_0RC1RD_1LA0RF_1RE0LD_1RC1RG_1RB1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LD_1RA0LF_1LE0RD_1LC1LG_1LB1RE_---1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1002_05 : ~halts (TM_from_str "1RB1LD_0RC1RD_1LD1RG_1RE0LA_---0RF_1LC1RA_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LD_1RD1LG_1LE0RA_---0LF_1RC1LA_1LA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1002_06 : ~halts (TM_from_str "1RB1LD_0RC1RE_0RD0LD_1LA0LA_0RF0RG_0LD---_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_0LD0RD_1RA0RA_0LF0LG_0RD---_0LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1002_07 : ~halts (TM_from_str "1RB1LD_0RC1RE_0RD0LE_1LA0LA_0RF0RG_0LD---_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_0LD0RE_1RA0RA_0LF0LG_0RD---_0LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1002_08 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LC0LA_1LA0LA_0RF0RA_---0RG_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1RC0RA_1RA0RA_0LF0LA_---0LG_0LB1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1002_09 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LC1RA_1LA0LA_0RF0RD_0RG0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1RC1LA_1RA0RA_0LF0LD_0LG0RD_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1002_10 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LC1RA_1LA0LA_0RF0RD_1RG0LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1RC1LA_1RA0RA_0LF0LD_1LG0RD_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1002_11 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LC1RA_1LA0LA_0RF0RD_1RG0LD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1RC1LA_1RA0RA_0LF0LD_1LG0RD_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1002_12 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD---_1LA0LF_0RG1RB_1LA1LA_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1RD---_1RA0RF_0LG1LB_1RA1RA_1LF0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_1002_13 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD1LF_1LB1LA_1RA0LD_1RG0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1RD1RF_1RB1RA_1LA0RD_1LG0RA_---0LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1002_14 : ~halts (TM_from_str "1RB1LD_0RC1RE_1RD---_1LA0LG_0RF1RB_1RG0RD_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1LD---_1RA0RG_0LF1LB_1LG0LD_1RA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1002_15 : ~halts (TM_from_str "1RB1LD_0RC1RE_1RD1RB_1LA0RF_0LD0LC_1LD0RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1LD1LB_1RA0LF_0RD0RC_1RD0LG_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1002_16 : ~halts (TM_from_str "1RB1LD_0RC1RE_1RD1RC_1LA0LA_0LA0RF_1LA1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1LD1LC_1RA0RA_0RA0LF_1RA1LG_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1002_17 : ~halts (TM_from_str "1RB1LD_0RC1RE_1RD1RC_1LA0LA_1RF0RF_0RA1RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1LD1LC_1RA0RA_1LF0LF_0LA1LG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1002_18 : ~halts (TM_from_str "1RB1LD_0RC1RF_0LD0LA_1RE0LA_1LA0RA_1RG0LD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_0RD0RA_1LE0RA_1RA0LA_1LG0RD_---0LE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1002_19 : ~halts (TM_from_str "1RB1LD_0RC1RF_0LD0LD_1RE1LA_1RC0RA_0RG0LC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_0RD0RD_1LE1RA_1LC0LA_0LG0RC_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1002_20 : ~halts (TM_from_str "1RB1LD_0RC1RF_0LD0LE_1LE0LE_1RA1LD_0RG0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_0RD0RE_1RE0RE_1LA1RD_0LG0LA_---0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1002_21 : ~halts (TM_from_str "1RB1LD_0RC1RF_0LD0LE_1LE0LE_1RA1LD_1RG0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_0RD0RE_1RE0RE_1LA1RD_1LG0LA_---0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1002_22 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD0RD_0LE0LA_1RG1LA_0RE0LF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_1RD0LD_0RE0RA_1LG1RA_0LE0RF_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1002_23 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD0RE_0LA0LE_1LA1LE_0RG0RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_1RD0LE_0RA0RE_1RA1RE_0LG0LC_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1002_24 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD1RA_0LE0LA_1RC0LE_0RA0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_1RD1LA_0RE0RA_1LC0RE_0LA0LG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
