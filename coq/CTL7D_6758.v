(* CTL7D_6758.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6758) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6758_00 : ~halts (TM_from_str "1RB1RF_0RC1RG_1LD1RA_1LD1LE_0LA0LE_1RD0RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC1LG_1RD1LA_1RD1RE_0RA0RE_1LD0LA_---0LB") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6758_01 : ~halts (TM_from_str "1RB1RF_1LB0LC_1LD0LG_1LE0LD_1RF---_0RF1RA_0LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RB0RC_1RD0RG_1RE0RD_1LF---_0LF1LA_0RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6758_02 : ~halts (TM_from_str "1RB1RF_1LC0LB_0RD0LB_0RG1RE_1RF0LB_0RA0RC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RB_0LD0RB_0LG1LE_1LF0RB_0LA0LC_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6758_03 : ~halts (TM_from_str "1RB1RF_1LC0RA_1LD0LB_1RE1LB_---0RB_0RG1RD_0LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_1RD0RB_1LE1RB_---0LB_0LG1LD_0RG0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6758_04 : ~halts (TM_from_str "1RB1RF_1LC0RB_0LD1RB_0RD1LE_1RA1LG_0LC1LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LB_0RD1LB_0LD1RE_1LA1RG_0RC1RF_0RB---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6758_05 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LE0LD_1LE1LB_0RA0RD_1RG0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LD_1RE0RD_1RE1RB_0LA0LD_1LG0LA_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6758_06 : ~halts (TM_from_str "1RB1RF_1LC0RE_0RD0LB_---1RA_1LF1RG_1LB1RA_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_0LD0RB_---1LA_1RF1LG_1RB1LA_0LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6758_07 : ~halts (TM_from_str "1RB1RF_1LC1RA_1RD0LD_1LE1LA_1RA0LF_0RB0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1LD0RD_1RE1RA_1LA0RF_0LB0RG_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6758_08 : ~halts (TM_from_str "1RB1RF_1LC1RB_0LG0LD_1RE1LD_1LA0RB_1RD1RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LB_0RG0RD_1LE1RD_1RA0LB_1LD1LA_---1RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6758_09 : ~halts (TM_from_str "1RB1RF_1LC1RB_0LG0LD_1RE1LD_1RA0RB_1LD1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LB_0RG0RD_1LE1RD_1LA0LB_1RD1LA_---0RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6758_10 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LD1LC_0RE0LF_1RA0LB_0LG0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RD1RC_0LE0RF_1LA0RB_0RG0LB_---1LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6758_11 : ~halts (TM_from_str "1RB1RF_1LC1RG_---0LD_1RE0LF_1RA0LG_1LE0LB_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_---0RD_1LE0RF_1LA0RG_1RE0RB_1LA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6758_12 : ~halts (TM_from_str "1RB1RF_1LC1RG_1LE1LD_0LC0RE_0RA1LB_1RE0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LG_1RE1RD_0RC0LE_0LA1RB_1LE0LA_---0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6758_13 : ~halts (TM_from_str "1RB1RF_1RC---_1LD1LC_1LE1RD_1RA0LC_0RE1RG_1LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC---_1RD1RC_1RE1LD_1LA0RC_0LE1LG_1RF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6758_14 : ~halts (TM_from_str "1RB1RF_1RC0LE_1RD1RG_1RE0LD_1LF0RD_1LB0RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_1LD1LG_1LE0RD_1RF0LD_1RB0LA_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6758_15 : ~halts (TM_from_str "1RB1RF_1RC0RD_0LD---_0RA1LE_0LD1LE_0RA1RG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LD_0RD---_0LA1RE_0RD1RE_0LA1LG_1LD0RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6758_16 : ~halts (TM_from_str "1RB1RF_1RC0RE_1LD1RD_0RA0LE_1LC0LC_1RA0RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LE_1RD1LD_0LA0RE_1RC0RC_1LA0LG_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6758_17 : ~halts (TM_from_str "1RB1RF_1RC1LB_1RD0LA_1LE0LE_1RB0LD_0RA1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RB_1LD0RA_1RE0RE_1LB0RD_0LA1LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6758_18 : ~halts (TM_from_str "1RB1RF_1RC1LB_1RD0RA_1LE0LE_1RB0LD_0RA0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RB_1LD0LA_1RE0RE_1LB0RD_0LA0LG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6758_19 : ~halts (TM_from_str "1RB1RF_1RC1LE_1LD0RG_1RF1LB_0RF1LD_1RA0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_1RD0LG_1LF1RB_0LF1RD_1LA0RB_---0LF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6758_20 : ~halts (TM_from_str "1RB1RF_1RC1RD_0RD1RG_0LE0RF_1LF0LD_1RA1LD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LD_0LD1LG_0RE0LF_1RF0RD_1LA1RD_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6758_21 : ~halts (TM_from_str "1RB1RG_0LC0RB_1LF1RD_1LE1LG_---0LC_1RA1LD_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LB_1RF1LD_1RE1RG_---0RC_1LA1RD_1RA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6758_22 : ~halts (TM_from_str "1RB1RG_0LC1RA_1RF1LD_1RD0RE_0RB1LB_1LC---_0RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LA_1LF1RD_1LD0LE_0LB1RB_1RC---_0LC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6758_23 : ~halts (TM_from_str "1RB1RG_0RC0LD_1LD0RE_0LE0LC_0RF0LD_1RA1LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RD_1RD0LE_0RE0RC_0LF0RD_1LA1RG_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6758_24 : ~halts (TM_from_str "1RB1RG_0RC0LD_1RD1RF_1LE0RC_0RA0LF_1LB1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RD_1LD1LF_1RE0LC_0LA0RF_1RB1LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
