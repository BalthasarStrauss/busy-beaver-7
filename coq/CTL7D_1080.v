(* CTL7D_1080.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1080) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1080_00 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RF_1RA0LE_0LG0LD_0LB0LC_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LF_1LA0RE_0RG0RD_0RB0RC_1LG0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1080_01 : ~halts (TM_from_str "1RB---_1RC1RC_1RD0RC_0LE0LD_0RB0LF_1LA0RG_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LC_1LD0LC_0RE0RD_0LB0RF_1RA0LG_1RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1080_02 : ~halts (TM_from_str "1RB---_1RC1RC_1RD0RG_1LE0LD_1LG1LF_0LD0LF_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LC_1LD0LG_1RE0RD_1RG1RF_0RD0RF_0LB1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1080_03 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0RA_1LF0LE_0LC0LD_1RB0LG_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD0LA_1RF0RE_0RC0RD_1LB0RG_1RF0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1080_04 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0RG_1LE1LD_0RF0LG_1RA0RC_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD0LG_1RE1RD_0LF0RG_1LA0LC_1RC0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1080_05 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LB_1RF0LC_0RD0LD_0RC0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RB_1LF0RC_0LD0RD_0LC0LG_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1080_06 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1LB_1RF0LC_1RG0LD_0RC0RG_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1RB_1LF0RC_1LG0RD_0LC0LG_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1080_07 : ~halts (TM_from_str "1RB---_1RC1RG_1LD1RG_1LE0LE_1RF0LD_0RC0RD_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD1LG_1RE0RE_1LF0RD_0LC0LD_1RE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1080_08 : ~halts (TM_from_str "1RB0LA_0LC0RF_---1LD_0LE1LE_1RA1LC_0RG1LA_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0LF_---1RD_0RE1RE_1LA1RC_0LG1RA_0RA0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1080_09 : ~halts (TM_from_str "1RB0LA_0RC0RA_1LD1RG_1RE1LA_1RF1LF_1RC0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_1RD1LG_1LE1RA_1LF1RF_1LC0RE_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1080_10 : ~halts (TM_from_str "1RB0LA_0RC1RB_0RD0LF_1RE0LE_1RF1LG_1LG1RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LB_0LD0RF_1LE0RE_1LF1RG_1RG1LG_---1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1080_11 : ~halts (TM_from_str "1RB0LA_0RC1RB_0RD1RG_1LE---_0LF1LF_1LA1LE_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LB_0LD1LG_1RE---_0RF1RF_1RA1RE_1RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1080_12 : ~halts (TM_from_str "1RB0LA_0RC1RC_0LD1RE_1LA1RB_0RF0RG_1LA1LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LC_0RD1LE_1RA1LB_0LF0LG_1RA1RF_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1080_13 : ~halts (TM_from_str "1RB0LA_1LC---_0LD0LC_0LE0LF_1RE0RF_1RG1RA_1LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC---_0RD0RC_0RE0RF_1LE0LF_1LG1LA_1RG0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1080_14 : ~halts (TM_from_str "1RB0LA_1LC0RB_1LD1RC_0RF0LE_1RD0LE_1RA1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LB_1RD1LC_0LF0RE_1LD0RE_1LA1LG_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1080_15 : ~halts (TM_from_str "1RB0LA_1LC0RC_---1LD_1LE1LG_1RF0LD_1RA0RE_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LC_---1RD_1RE1RG_1LF0RD_1LA0LE_1RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1080_16 : ~halts (TM_from_str "1RB0LA_1LC0RC_1RD1LA_1RB0RE_0LF1RF_1LA0RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LC_1LD1RA_1LB0LE_0RF1LF_1RA0LG_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1080_17 : ~halts (TM_from_str "1RB0LA_1LC0RD_---0LD_1RE0LE_1RF1LC_1LG0LB_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_---0RD_1LE0RE_1LF1RC_1RG0RB_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1080_18 : ~halts (TM_from_str "1RB0LA_1LC0RD_1LA0LC_0RE0RE_0LF0RF_1RA0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1RA0RC_0LE0LE_0RF0LF_1LA0LG_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1080_19 : ~halts (TM_from_str "1RB0LA_1LC0RE_1RB1LD_1RB0LE_1RC1RF_1RA0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_1LB1RD_1LB0RE_1LC1LF_1LA0LG_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1080_20 : ~halts (TM_from_str "1RB0LA_1LC0RG_1LD1RC_1RB1LE_1LD1LF_1LA0LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LG_1RD1LC_1LB1RE_1RD1RF_1RA0RD_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1080_21 : ~halts (TM_from_str "1RB0LA_1LC1RD_---1LA_0LG0RE_1LE1RF_1RA1LB_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_---1RA_0RG0LE_1RE1LF_1LA1RB_0RC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1080_22 : ~halts (TM_from_str "1RB0LA_1LC1RD_1RE1LA_0RC1LE_1RG1RF_---0LB_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LD_1LE1RA_0LC1RE_1LG1LF_---0RB_1LA1RC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1080_23 : ~halts (TM_from_str "1RB0LA_1RC---_1RD0RF_1RE0LF_1RF0RC_0LG0RD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1LD0LF_1LE0RF_1LF0LC_0RG0LD_1LA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1080_24 : ~halts (TM_from_str "1RB0LA_1RC0LD_0RD1RE_0LE1RG_1LF0LC_---0LA_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RD_0LD1LE_0RE1LG_1RF0RC_---0RA_0LB0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
