(* CTL7D_6616.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6616) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6616_00 : ~halts (TM_from_str "1RB0RF_1LC0LF_1RB0RD_1RE0LE_1LD0LA_1RG0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_1LB0LD_1LE0RE_1RD0RA_1LG0RA_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6616_01 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LA0LD_1RA0LE_0RF0LF_0RC0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RA0RD_1LA0RE_0LF0RF_0LC0LG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6616_02 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD0LD_1RA1LC_1LD---_1LG1RF_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD0RD_1LA1RC_1RD---_1RG1LF_0RC1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6616_03 : ~halts (TM_from_str "1RB0RG_0LC0LF_1RC1LD_0LB1RE_0RA1LB_1LD1RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RF_1LC1RD_0RB1LE_0LA1RB_1RD1LE_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6616_04 : ~halts (TM_from_str "1RB0RG_0LC0RA_---1RD_1LE0LB_1LF1LD_1RA0LA_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LA_---1LD_1RE0RB_1RF1RD_1LA0RA_1LB0RF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6616_05 : ~halts (TM_from_str "1RB1LB_1LC0LD_---0LD_1LE0RF_1RF0LE_1LG0RD_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RD_---0RD_1RE0LF_1LF0RE_1RG0LD_0RD0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6616_06 : ~halts (TM_from_str "1RB1LB_1LC0LG_0RE1RD_0RF0LA_1LE1RC_1LG0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC0RG_0LE1LD_0LF0RA_1RE1LC_1RG0LG_1RC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6616_07 : ~halts (TM_from_str "1RB1LC_0RC0RG_1LD1RB_0RE1LA_1LG1LF_0LD---_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LG_1RD1LB_0LE1RA_1RG1RF_0RD---_1LC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6616_08 : ~halts (TM_from_str "1RB1LC_1LC0LF_1RD1LB_1RA0RE_0LC0RA_0LG1LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RF_1LD1RB_1LA0LE_0RC0LA_0RG1RB_---1LD") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6616_09 : ~halts (TM_from_str "1RB1LC_1LC1LF_1RD0LB_1RA1RE_1RF0RG_1LA0RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1RF_1LD0RB_1LA1LE_1LF0LG_1RA0LC_---0LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6616_10 : ~halts (TM_from_str "1RB1LD_0RC0RE_0RD1LA_1RE1LF_0RF1LE_1LG0LA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_0LD1RA_1LE1RF_0LF1RE_1RG0RA_1RD---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6616_11 : ~halts (TM_from_str "1RB1LD_1RC---_0RD0RF_0LE0LA_1LF1LG_0RG0LD_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0LD0LF_0RE0RA_1RF1RG_0LG0RD_1RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6616_12 : ~halts (TM_from_str "1RB1LE_0RC0RD_1LA0LG_1RE1RB_1LF0LA_---0LC_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0LD_1RA0RG_1LE1LB_1RF0RA_---0RC_1LA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6616_13 : ~halts (TM_from_str "1RB1LE_0RC1RB_1RD0RB_1LA0RF_1RD---_0LG1LF_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1LB_1LD0LB_1RA0LF_1LD---_0RG1RF_1RD0RF") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6616_14 : ~halts (TM_from_str "1RB1LF_0LC0LA_1LE0RD_1LB0RC_1RD0LE_---0RG_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC0RA_1RE0LD_1RB0LC_1LD0RE_---0LG_0RD0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6616_15 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD1RE_0RE---_1RF0RC_0LG1LB_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD1LE_0LE---_1LF0LC_0RG1RB_0LA1RG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6616_16 : ~halts (TM_from_str "1RB1LF_1LC1LD_1RE0RB_0LB1LG_1RA0RE_---1RC_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RD_1LE0LB_0RB1RG_1LA0LE_---1LC_1RD0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6616_17 : ~halts (TM_from_str "1RB1LF_1LC1RB_1RE0RD_1LA1RC_1LA---_0LG1LD_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_1LE0LD_1RA1LC_1RA---_0RG1RD_0LA1RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6616_18 : ~halts (TM_from_str "1RB1LG_0LC0RE_1LF0LD_1LA0LA_0RF---_1RA0RA_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC0LE_1RF0RD_1RA0RA_0LF---_1LA0LA_1RC1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6616_19 : ~halts (TM_from_str "1RB1LG_0RC0RC_1RD---_1RE0LF_1LF0RE_1RD1LA_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LC_1LD---_1LE0RF_1RF0LE_1LD1RA_1LA0RE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6616_20 : ~halts (TM_from_str "1RB1LG_1LC0LD_0RA1LA_0RF0RE_1RF0LB_1RA0RD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RD_0LA1RA_0LF0LE_1LF0RB_1LA0LD_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6616_21 : ~halts (TM_from_str "1RB1RA_0LC1LG_0LD0LB_0RE0LF_0RF---_1RA1RD_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1RG_0RD0RB_0LE0RF_0LF---_1LA1LD_1RB0LF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6616_22 : ~halts (TM_from_str "1RB1RA_0RC0RD_0RD0RD_0LE0RA_1LF---_1LG0RG_0LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LD_0LD0LD_0RE0LA_1RF---_1RG0LG_0RB0RD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6616_23 : ~halts (TM_from_str "1RB1RA_0RC0RF_1RD---_1LE1LD_0RA0LD_1RG1RB_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LF_1LD---_1RE1RD_0LA0RD_1LG1LB_0RD1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6616_24 : ~halts (TM_from_str "1RB1RA_0RC0RF_1RD1RG_1LE1LD_0RA0LD_1RA1RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LF_1LD1LG_1RE1RD_0LA0RD_1LA1LB_0LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
