(* CTL7D_2031.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2031) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2031_00 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RE1LD_1RE1LB_---0RF_0LD1RA_0LF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_1LE1RD_1LE1RB_---0LF_0RD1LA_0RF1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2031_01 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RE1LD_1RE1LB_---0RF_0LD1RA_1LB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_1LE1RD_1LE1RB_---0LF_0RD1LA_1RB1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2031_02 : ~halts (TM_from_str "1RB1RG_1LC0LF_1RE1LD_1RE1LB_---0RF_0LD1RA_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_1LE1RD_1LE1RB_---0LF_0RD1LA_1LF1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2031_03 : ~halts (TM_from_str "1RB1RG_1LC0LG_1LD0LB_0RE1RD_1LF1RE_1LA0LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RG_1RD0RB_0LE1LD_1RF1LE_1RA0RD_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2031_04 : ~halts (TM_from_str "1RB1RG_1LC0RA_---0LD_1LE0LE_1RB1LF_1LC0LE_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_---0RD_1RE0RE_1LB1RF_1RC0RE_1LA1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2031_05 : ~halts (TM_from_str "1RB1RG_1LC0RA_---0LD_1LE0RA_0LF0RC_1LG1LD_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_---0RD_1RE0LA_0RF0LC_1RG1RD_0LD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2031_06 : ~halts (TM_from_str "1RB1RG_1LC0RA_---1LD_0LE0LA_0RF0LD_1RA0RC_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_---1RD_0RE0RA_0LF0RD_1LA0LC_0LE0RB") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2031_07 : ~halts (TM_from_str "1RB1RG_1LC0RA_---1LD_0LE0LE_1RF1LG_1RA0RB_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_---1RD_0RE0RE_1LF1RG_1LA0LB_0RD0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2031_08 : ~halts (TM_from_str "1RB1RG_1LC0RA_---1LD_0LE0LF_0RF0LB_1RB0LF_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_---1RD_0RE0RF_0LF0RB_1LB0RF_1LF0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2031_09 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LB1LD_0LE0LG_1RF1LA_1RC---_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0RB1RD_0RE0RG_1LF1RA_1LC---_1LF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2031_10 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LF0LD_0LE0LC_1RA0LF_1LE0RC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0RF0RD_0RE0RC_1LA0RF_1RE0LC_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2031_11 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LF0LD_0LE0LC_1RA0LF_1RC1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0RF0RD_0RE0RC_1LA0RF_1LC1RE_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2031_12 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LG1LD_0LE---_0LF0RA_0LB1LD_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0RG1RD_0RE---_0RF0LA_0RB1RD_1RA0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2031_13 : ~halts (TM_from_str "1RB1RG_1LC0RA_0LG1LD_0LE---_0LF1RF_0LB1LD_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0RG1RD_0RE---_0RF1LF_0RB1RD_1RA0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2031_14 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RD0LB_---1RE_0RF1RB_1LG0LF_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0LD0RB_---1LE_0LF1LB_1RG0RF_1LD1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2031_15 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_1LC1LF_1LA1RC_0LC0LB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_1RC1RF_1RA1LC_0RC0RB_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2031_16 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_1LC1LF_1LA1RC_0LC0RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_1RC1RF_1RA1LC_0RC0LB_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2031_17 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RE0LD_1LC1LF_1LA1RC_0LC0RF_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0LE0RD_1RC1RF_1RA1LC_0RC0LF_1LC---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2031_18 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RF0LD_1LE0LF_0LC0LE_1RF0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0LF0RD_1RE0RF_0RC0RE_1LF0LA_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2031_19 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RF0LD_1LE0RD_0LC0LE_1RF0RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0LF0RD_1RE0LD_0RC0RE_1LF0LA_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2031_20 : ~halts (TM_from_str "1RB1RG_1LC0RA_0RF0LD_1LE0RD_0LC0LE_1RF0RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_0LF0RD_1RE0LD_0RC0RE_1LF0LA_1LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2031_21 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LA0LD_1LE---_0RF1RF_1LC1LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RA0RD_1RE---_0LF1LF_1RC1RG_1RF0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2031_22 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LA0LD_1LE---_1LF0LF_1LC1LE_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RA0RD_1RE---_1RF0RF_1RC1RE_1RF0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2031_23 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LA0LD_1RE---_0LF---_1LC1LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RA0RD_1LE---_0RF---_1RC1RG_1RF0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2031_24 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LA1LD_1RE---_1LF0LF_1LC1LE_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RA1RD_1LE---_1RF0RF_1RC1RE_1RF0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
