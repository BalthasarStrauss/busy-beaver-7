(* CTL7D_1320.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1320) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1320_00 : ~halts (TM_from_str "1RB0LA_1LC1LF_---1LD_0LE0LA_0RA0LB_0LE1RG_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1RF_---1RD_0RE0RA_0LA0RB_0RE1LG_1LA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1320_01 : ~halts (TM_from_str "1RB0LA_1LC1RA_0LD0LC_1LE1RG_1RF0RE_0RB1RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LA_0RD0RC_1RE1LG_1LF0LE_0LB1LD_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1320_02 : ~halts (TM_from_str "1RB0LA_1LC1RF_0LD0RD_---1LE_1LA1RG_1RE0RB_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LF_0RD0LD_---1RE_1RA1LG_1LE0LB_0LF1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1320_03 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0RF_0LA0LE_1RF1LD_1RG1RC_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1RD0LF_0RA0RE_1LF1RD_1LG1LC_0LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1320_04 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RG_---0LE_1RF1LE_0RA1LD_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LG_---0RE_1LF1RE_0LA1RD_0LD1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1320_05 : ~halts (TM_from_str "1RB0LA_1RC1LD_1LB0RE_0RA0LB_0RF0RA_1LA1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RD_1RB0LE_0LA0RB_0LF0LA_1RA1LG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1320_06 : ~halts (TM_from_str "1RB0LA_1RC1LF_1LD1RA_1LE0LD_0LF0LG_1RF0RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RF_1RD1LA_1RE0RD_0RF0RG_1LF0LB_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1320_07 : ~halts (TM_from_str "1RB0LA_1RC1RA_0RD0RE_1LE1RA_0LF1RG_1LC1LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LA_0LD0LE_1RE1LA_0RF1LG_1RC1RA_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1320_08 : ~halts (TM_from_str "1RB0LA_1RC1RF_0LD0RE_0RA1LA_1RA---_1RG0RD_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LF_0RD0LE_0LA1RA_1LA---_1LG0LD_1LD1RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1320_09 : ~halts (TM_from_str "1RB0LB_0LC0LA_1RC0RD_1LE1RF_1LB0LG_0RE1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RA_1LC0LD_1RE1LF_1RB0RG_0LE1LE_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1320_10 : ~halts (TM_from_str "1RB0LB_0LC1RF_0RG1LD_0LE0LA_1RA0LG_1LB0RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LF_0LG1RD_0RE0RA_1LA0RG_1RB0LF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1320_11 : ~halts (TM_from_str "1RB0LB_0RC0RB_1LD1LE_0LE0LF_0LD0RA_1RG1RC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LB_1RD1RE_0RE0RF_0RD0LA_1LG1LC_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1320_12 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD1RA_1LE1LF_0LA0LD_0LG0RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LE_1RD1LA_1RE1RF_0RA0RD_0RG0LE_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1320_13 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LC1LD_1LE---_0RF1LF_1RB1RG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_1RC1RD_1RE---_0LF1RF_1LB1LG_0LB0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1320_14 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RD0LD_1RA0LC_1RF---_1RD1RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1LD0RD_1LA0RC_1LF---_1LD1LG_0LD1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1320_15 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LA0LD_0RE1LF_0LC1RG_1RD0RC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1RA0RD_0LE1RF_0RC1LG_1LD0LC_0LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1320_16 : ~halts (TM_from_str "1RB0LB_1LC1LB_1RE0LD_1LE1LG_1RF1LE_1LB0RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RB_1LE0RD_1RE1RG_1LF1RE_1RB0LE_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1320_17 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RD0LC_1LD0RA_0RF1RG_1RA0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1LD0RC_1RD0LA_0LF1LG_1LA0RE_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1320_18 : ~halts (TM_from_str "1RB0LB_1RC0LC_1LD1RE_1RG0LA_0RF---_1LF1RD_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RC_1RD1LE_1LG0RA_0LF---_1RF1LD_1RG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1320_19 : ~halts (TM_from_str "1RB0LB_1RC0RD_0LD1RE_0LA1LC_1RG0LF_---1LD_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LD_0RD1LE_0RA1RC_1LG0RF_---1RD_1LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1320_20 : ~halts (TM_from_str "1RB0LB_1RC0RF_0LD0RE_1LB1LD_0LA1RE_1RA0RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LF_0RD0LE_1RB1RD_0RA1LE_1LA0LG_---0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1320_21 : ~halts (TM_from_str "1RB0LB_1RC0RG_1LD0RF_1RE0LE_1RB0LD_1RA1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LG_1RD0LF_1LE0RE_1LB0RD_1LA1LE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1320_22 : ~halts (TM_from_str "1RB0LB_1RC1LE_1LD0RA_1RE0LA_0LD1RF_---0RG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RE_1RD0LA_1LE0RA_0RD1LF_---0LG_1LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1320_23 : ~halts (TM_from_str "1RB0LB_1RC1LF_1LD1LE_0LA1LD_0LC0RF_0LG0RD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_1RD1RE_0RA1RD_0RC0LF_0RG0LD_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1320_24 : ~halts (TM_from_str "1RB0LB_1RC1RB_1LD0RF_1RE0LE_1RB0LD_1RA0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LB_1RD0LF_1LE0RE_1LB0RD_1LA0LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
