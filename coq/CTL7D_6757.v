(* CTL7D_6757.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6757) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6757_00 : ~halts (TM_from_str "1RB1RE_1LC0LG_1RF0LD_1RE0LC_0RD---_0RB1LG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RG_1LF0RD_1LE0RC_0LD---_0LB1RG_1LA1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6757_01 : ~halts (TM_from_str "1RB1RE_1LC0RF_0LA1LD_1LE0LD_1RF0LG_1LE0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_0RA1RD_1RE0RD_1LF0RG_1RE0LA_---1RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6757_02 : ~halts (TM_from_str "1RB1RE_1LC0RF_1RE0LD_1LC1LE_1LD0RA_1RG---_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1LE0RD_1RC1RE_1RD0LA_1LG---_1RA1LG") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6757_03 : ~halts (TM_from_str "1RB1RE_1LC1LB_1LD0LB_0RE---_0LF1RF_0RB1RG_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1RD0RB_0LE---_0RF1LF_0LB1LG_0LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6757_04 : ~halts (TM_from_str "1RB1RE_1LC1LB_1RD0LB_---1RE_0RA1RF_1LC1RG_0RD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_1LD0RB_---1LE_0LA1LF_1RC1LG_0LD1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6757_05 : ~halts (TM_from_str "1RB1RE_1LC1LE_0LD0LB_1RD0LB_0RA0RF_0RG1LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RE_0RD0RB_1LD0RB_0LA0LF_0LG1RE_---0LE") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6757_06 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LA0LD_1RA1LD_---1RF_1RG0LC_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RA0RD_1LA1RD_---1LF_1LG0RC_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6757_07 : ~halts (TM_from_str "1RB1RE_1LC1RB_1LD0LB_0RE1LD_1RF0RA_---1RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1RD0RB_0LE1RD_1LF0LA_---1LG_1LA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6757_08 : ~halts (TM_from_str "1RB1RE_1LC1RD_1RB0LD_1RA0LA_0RF1RG_0RC1RD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LD_1LB0RD_1LA0RA_0LF1LG_0LC1LD_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6757_09 : ~halts (TM_from_str "1RB1RE_1LC1RE_1LF0LD_0LE1RD_0RF0LB_1RG---_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LE_1RF0RD_0RE1LD_0LF0RB_1LG---_0LA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6757_10 : ~halts (TM_from_str "1RB1RE_1LC1RF_0LE0LD_1LC1LD_0RA1RB_0RG1RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_0RE0RD_1RC1RD_0LA1LB_0LG1LE_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6757_11 : ~halts (TM_from_str "1RB1RE_1LC1RF_1LD1RC_0RA1LA_---0LD_0RB1RG_0RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LF_1RD1LC_0LA1RA_---0RD_0LB1LG_0LD1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6757_12 : ~halts (TM_from_str "1RB1RE_1RC0LA_1LD0RF_1LD1LE_1RB1RC_---0RG_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RA_1RD0LF_1RD1RE_1LB1LC_---0LG_0LD0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6757_13 : ~halts (TM_from_str "1RB1RE_1RC0LA_1LD0RF_1LD1LE_1RB1RC_---0RG_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RA_1RD0LF_1RD1RE_1LB1LC_---0LG_0LD0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6757_14 : ~halts (TM_from_str "1RB1RE_1RC0LB_0RD0RA_1LD1LB_1RF1RB_0LE0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RB_0LD0LA_1RD1RB_1LF1LB_0RE0LG_---0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6757_15 : ~halts (TM_from_str "1RB1RE_1RC0LB_0RD0RA_1LD1LB_1RF1RB_1LA0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RB_0LD0LA_1RD1RB_1LF1LB_1RA0LG_---0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6757_16 : ~halts (TM_from_str "1RB1RE_1RC0LB_1LD0LC_0RA0LC_1RF0RG_0RE0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RB_1RD0RC_0LA0RC_1LF0LG_0LE0RE_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6757_17 : ~halts (TM_from_str "1RB1RE_1RC0LC_1LD1LB_0LB0RA_1RF0RG_0RC1LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RC_1RD1RB_0RB0LA_1LF0LG_0LC1RB_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6757_18 : ~halts (TM_from_str "1RB1RE_1RC1RC_0LD1RG_1RA1LD_1RF0LE_1RG---_0RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC1LC_0RD1LG_1LA1RD_1LF0RE_1LG---_0LC0LB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6757_19 : ~halts (TM_from_str "1RB1RF_0LC0RC_0RG0LD_1RA1RE_1LF---_1RD0LF_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LC_0LG0RD_1LA1LE_1RF---_1LD0RF_0LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6757_20 : ~halts (TM_from_str "1RB1RF_0LC0RC_0RG0LD_1RA1RE_1LF---_1RD0LF_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LC_0LG0RD_1LA1LE_1RF---_1LD0RF_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6757_21 : ~halts (TM_from_str "1RB1RF_0RC---_1LD0RA_1LE1LC_1RA1LF_0LG0RA_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC---_1RD0LA_1RE1RC_1LA1RF_0RG0LA_1LE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6757_22 : ~halts (TM_from_str "1RB1RF_0RC0LB_1LD1RE_1LB0RG_1RD0RA_---0LD_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RB_1RD1LE_1RB0LG_1LD0LA_---0RD_1LA0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6757_23 : ~halts (TM_from_str "1RB1RF_0RC0LC_1LD0LD_1LE0LA_1RD0RB_1RG---_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0RC_1RD0RD_1RE0RA_1LD0LB_1LG---_0LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6757_24 : ~halts (TM_from_str "1RB1RF_0RC0RA_1LD0LG_0LE0LC_1RF1RC_0RB0LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LA_1RD0RG_0RE0RC_1LF1LC_0LB0RD_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
