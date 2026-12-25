(* CTL7D_035.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 35) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_035_00 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD0RE_0LA1LD_1RF0RD_1RA1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD0LE_0RA1RD_1LF0LD_1LA1LA_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_035_01 : ~halts (TM_from_str "1RB0LA_1RC1RG_1LD0RE_0LA1LD_1RF1LB_1RA1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_1RD0LE_0RA1RD_1LF1RB_1LA1LA_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_035_02 : ~halts (TM_from_str "1RB0LB_0LC0LA_1RF0RD_1RE0LB_0RB1RE_1RG---_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RA_1LF0LD_1LE0RB_0LB1LE_1LG---_1RD1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_035_03 : ~halts (TM_from_str "1RB0LB_0LC0LD_0RE1LA_---1LC_1LF1RC_1RG0RE_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RD_0LE1RA_---1RC_1RF1LC_1LG0LE_1RA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_035_04 : ~halts (TM_from_str "1RB0LB_0LC0LD_0RE1LA_---1LC_1LF1RC_1RG0RE_1LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RD_0LE1RA_---1RC_1RF1LC_1LG0LE_1RD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_035_05 : ~halts (TM_from_str "1RB0LB_0LC0LD_0RE1LA_---1LC_1LF1RC_1RG0RE_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RD_0LE1RA_---1RC_1RF1LC_1LG0LE_1RE0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_035_06 : ~halts (TM_from_str "1RB0LB_0LC0LD_1LD1LA_0LF0RE_1RF0LG_1RA1LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RD_1RD1RA_0RF0LE_1LF0RG_1LA1RE_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_035_07 : ~halts (TM_from_str "1RB0LB_0LC0LD_1LD1LA_0LF0RE_1RF1LG_1RA1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RD_1RD1RA_0RF0LE_1LF1RG_1LA1RE_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_035_08 : ~halts (TM_from_str "1RB0LB_0LC0RD_0RF0LD_1LE1RD_0LF0RF_1LG1LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LD_0LF0RD_1RE1LD_0RF0LF_1RG1RA_1LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_035_09 : ~halts (TM_from_str "1RB0LB_0LC0RD_0RF0LD_1LE1RD_0LF1RB_0LG1LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LD_0LF0RD_1RE1LD_0RF1LB_0RG1RA_1LC---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_035_10 : ~halts (TM_from_str "1RB0LB_0LC0RD_1LA1LB_0LE1RE_1LF---_1RC0RG_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LD_1RA1RB_0RE1LE_1RF---_1LC0LG_1RB1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_035_11 : ~halts (TM_from_str "1RB0LB_0LC0RD_1RC0LD_1LE1RD_0LF0RF_0LG1LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LD_1LC0RD_1RE1LD_0RF0LF_0RG1RA_1LC---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_035_12 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RA0LD_1LB0LF_1RC---_1RG1LF_1RG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_1LA0RD_1RB0RF_1LC---_1LG1RF_1LG0LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_035_13 : ~halts (TM_from_str "1RB0LB_0LC0RE_1RG1LD_0LE0LF_1RA0LG_1LB0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_1LG1RD_0RE0RF_1LA0RG_1RB0RD_0LB---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_035_14 : ~halts (TM_from_str "1RB0LB_0LC0RG_0LF0RD_0RE1RB_1RF0LB_1LA1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_0RF0LD_0LE1LB_1LF0RB_1RA1RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_035_15 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RC1LD_0LE0RE_0LF1LA_1RC---_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_1LC1RD_0RE0LE_0RF1RA_1LC---_1RD1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_035_16 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RC1LD_0LE1RB_0LF1LA_0RB---_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_1LC1RD_0RE1LB_0RF1RA_0LB---_1RD1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_035_17 : ~halts (TM_from_str "1RB0LB_0LC1LA_1RE1RD_1LB---_0RF1RG_1LC1RC_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RA_1LE1LD_1RB---_0LF1LG_1RC1LC_0RA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_035_18 : ~halts (TM_from_str "1RB0LB_0LC1LB_0LE0RD_1LA1RD_0RF1LG_1RF0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RB_0RE0LD_1RA1LD_0LF1RG_1LF0LC_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_035_19 : ~halts (TM_from_str "1RB0LB_0LC1RG_---1RD_1LE0RA_0RG0LF_0LE1LD_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LG_---1LD_1RE0LA_0LG0RF_0RE1RD_0LA1LA") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_035_20 : ~halts (TM_from_str "1RB0LB_0RC0LA_1LD1RE_0LA0LF_1RC---_1RA0RG_1LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RA_1RD1LE_0RA0RF_1LC---_1LA0LG_1RG1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_035_21 : ~halts (TM_from_str "1RB0LB_0RC0LF_1RD0LE_1RE1RB_1LC1LB_1LA0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RF_1LD0RE_1LE1LB_1RC1RB_1RA0LG_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_035_22 : ~halts (TM_from_str "1RB0LB_0RC0RG_1RD0LB_1RE0RG_1LF---_0LG0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LG_1LD0RB_1LE0LG_1RF---_0RG0RF_0LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_035_23 : ~halts (TM_from_str "1RB0LB_0RC0RG_1RD1LG_1RE0RG_1LF---_0LG0LF_0RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LG_1LD1RG_1LE0LG_1RF---_0RG0RF_0LA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_035_24 : ~halts (TM_from_str "1RB0LB_0RC1LA_0LD0RE_1LB---_1RC1LF_1RG0RG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RA_0RD0LE_1RB---_1LC1RF_1LG0LG_1LA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
