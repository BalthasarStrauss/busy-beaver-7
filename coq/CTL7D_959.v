(* CTL7D_959.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 959) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_959_00 : ~halts (TM_from_str "1RB---_1RC1RF_0RD0RB_1LE0LG_1LC0LF_1RA1LD_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0LD0LB_1RE0RG_1RC0RF_1LA1RD_0RF0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_959_01 : ~halts (TM_from_str "1RB---_1RC1RF_1LD0LG_1LF1LE_0LF0LD_1RB0RB_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_1RD0RG_1RF1RE_0RF0RD_1LB0LB_1RA1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_959_02 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RB_1RF0LE_1RA0LF_0LD0RA_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LB_1LF0RE_1LA0RF_0RD0LA_0LF0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_959_03 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RE_0RB0LE_1LC1LF_0RD0LA_0LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LE_0LB0RE_1RC1RF_0LD0RA_0RF1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_959_04 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1RF_0RE0LE_1RB0LF_1RD0LC_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD1LF_0LE0RE_1LB0RF_1LD0RC_1RE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_959_05 : ~halts (TM_from_str "1RB0LA_0LC0RD_1LC1LA_1RE1RA_1LB1RF_1RG---_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LD_1RC1RA_1LE1LA_1RB1LF_1LG---_1RC0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_959_06 : ~halts (TM_from_str "1RB0LA_0LC1RF_1LD1LC_0LE1LG_0RA1RE_---0RE_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LF_1RD1RC_0RE1RG_0LA1LE_---0LE_1LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_959_07 : ~halts (TM_from_str "1RB0LA_0RC0LF_0RD0RC_1RE0LF_0RF1RG_1LF1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0RF_0LD0LC_1LE0RF_0LF1LG_1RF1RA_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_959_08 : ~halts (TM_from_str "1RB0LA_0RC0RF_0RD0RA_1RE1LG_1LF---_1LD1RF_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LF_0LD0LA_1LE1RG_1RF---_1RD1LF_1RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_959_09 : ~halts (TM_from_str "1RB0LA_0RC1RA_1RD0RE_1RE1RA_1LF1LA_---1LG_0RC1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LA_1LD0LE_1LE1LA_1RF1RA_---1RG_0LC1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_959_10 : ~halts (TM_from_str "1RB0LA_0RC1RB_0RD0LC_1RE---_1LF0RC_1LA1LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LB_0LD0RC_1LE---_1RF0LC_1RA1RG_0RF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_959_11 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA0RB_1RD0LC_0RE1RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_0RD1LE_1RA0LB_1LD0RC_0LE1LG_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_959_12 : ~halts (TM_from_str "1RB0LA_0RC1RF_0LD1RE_1LA0RB_1RD0LC_0RE1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LF_0RD1LE_1RA0LB_1LD0RC_0LE1LG_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_959_13 : ~halts (TM_from_str "1RB0LA_0RC1RG_1RD0RA_1RE0LE_1LA1LF_0LD1LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LG_1LD0LA_1LE0RE_1RA1RF_0RD1RC_0RA---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_959_14 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RC1LA_1RF1LE_0LF---_1LA1RG_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1LC1RA_1LF1RE_0RF---_1RA1LG_0LB1LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_959_15 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LC1LD_1LA0LA_---0RF_0RG1RF_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RC1RD_1RA0RA_---0LF_0LG1LF_1LA0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_959_16 : ~halts (TM_from_str "1RB0LA_1LC0RE_1LD0LD_1LA1LB_1RF0RA_1RG1RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1RD0RD_1RA1RB_1LF0LA_1LG1LD_1RB---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_959_17 : ~halts (TM_from_str "1RB0LA_1LC0RF_0RE1LD_0LC1LG_0LB0RA_0RD1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_0LE1RD_0RC1RG_0RB0LA_0LD1LB_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_959_18 : ~halts (TM_from_str "1RB0LA_1LC1RG_0RE0LD_1LE---_0LF0RC_0RA0LC_0RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LG_0LE0RD_1RE---_0RF0LC_0LA0RC_0LF1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_959_19 : ~halts (TM_from_str "1RB0LA_1RC---_0RD1LA_1LE1RD_1LA1LF_1LE0RG_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_0LD1RA_1RE1LD_1RA1RF_1RE0LG_1LE1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_959_20 : ~halts (TM_from_str "1RB0LA_1RC0LB_1RD1RG_1LE0RF_1RB1LA_0RE1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RB_1LD1LG_1RE0LF_1LB1RA_0LE1LA_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_959_21 : ~halts (TM_from_str "1RB0LA_1RC0LE_1RD0RA_1LE0RF_---1LA_1RF0RG_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RE_1LD0LA_1RE0LF_---1RA_1LF0LG_1LC1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_959_22 : ~halts (TM_from_str "1RB0LA_1RC0RA_1RD1RF_1LE0RG_1RB0LF_1LE0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1LD1LF_1RE0LG_1LB0RF_1RE0RE_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_959_23 : ~halts (TM_from_str "1RB0LA_1RC0RG_1RD0RF_0LE0RF_1RA1LE_1RE1LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1LD0LF_0RE0LF_1LA1RE_1LE1RB_---1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_959_24 : ~halts (TM_from_str "1RB0LA_1RC1LA_1RD0LG_1RE---_1LB0RF_0RF1RG_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RA_1LD0RG_1LE---_1RB0LF_0LF1LG_1LE0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
