(* CTL7D_5198.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5198) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5198_00 : ~halts (TM_from_str "1RB0LE_1RC0RD_0LB0RA_1LE0RG_1LF1LA_0LA1LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_0RB0LA_1RE0LG_1RF1RA_0RA1RE_---0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5198_01 : ~halts (TM_from_str "1RB0LE_1RC0RG_0LD1RA_1LA1RD_0LD0LF_0LB0RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_0RD1LA_1RA1LD_0RD0RF_0RB0LE_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5198_02 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD1RB_1LF1LA_0RF0LC_0LB---_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD1LB_1RF1RA_0LF0RC_0RB---_1LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5198_03 : ~halts (TM_from_str "1RB0LE_1RC1RA_1LD1RF_0RA0RE_1LA1LD_1RG---_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LA_1RD1LF_0LA0LE_1RA1RD_1LG---_1RE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5198_04 : ~halts (TM_from_str "1RB0LE_1RC1RD_1RD0RD_1LE1RF_0LC1LA_0RG1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1LD0LD_1RE1LF_0RC1RA_0LG1LA_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5198_05 : ~halts (TM_from_str "1RB0LF_0LC0LA_1RD0LC_1RE0RC_1LB1RG_0RE1RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RA_1LD0RC_1LE0LC_1RB1LG_0LE1LE_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5198_06 : ~halts (TM_from_str "1RB0LF_0LC0LG_1LE0RD_1RC0RA_1LF1LC_1RB0LB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0RG_1RE0LD_1LC0LA_1RF1RC_1LB0RB_---1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5198_07 : ~halts (TM_from_str "1RB0LF_0LC0RC_1RF1RD_0RE---_1LA1RA_1LA0LG_0LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC0LC_1LF1LD_0LE---_1RA1LA_1RA0RG_0RF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5198_08 : ~halts (TM_from_str "1RB0LF_0LC1RF_1LD1LC_0LE0LA_1LA---_1RG0RA_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LF_1RD1RC_0RE0RA_1RA---_1LG0LA_1LB0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5198_09 : ~halts (TM_from_str "1RB0LF_0RC0RA_1LD0LE_1RE---_1RF0RE_1LA0LG_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1RD0RE_1LE---_1LF0LE_1RA0RG_0RC1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5198_10 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD1RF_0RE0LB_1LF1LA_0LG---_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD1LF_0LE0RB_1RF1RA_0RG---_1RA0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5198_11 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0RF_1RE0RA_0LC1LB_1LE1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA0LF_1LE0LA_0RC1RB_1RE1LG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5198_12 : ~halts (TM_from_str "1RB0LF_0RC1LF_0RD---_1RE0LG_1LB0RA_1LA0LG_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RF_0LD---_1LE0RG_1RB0LA_1RA0RG_0RA0LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5198_13 : ~halts (TM_from_str "1RB0LF_1LC0LA_1RE0RD_0RG1RC_1LB0RA_1LB---_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RA_1LE0LD_0LG1LC_1RB0LA_1RB---_0LB0LC") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5198_14 : ~halts (TM_from_str "1RB0LF_1LC0RB_0LG0RD_---1RE_1LA1RA_1LC1LE_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0RG0LD_---1LE_1RA1LA_1RC1RE_1LF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5198_15 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RA0LD_1LE0LD_1RF1LG_0RC0RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1LA0RD_1RE0RD_1LF1RG_0LC0LE_1LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5198_16 : ~halts (TM_from_str "1RB0LF_1LC0RC_1LD0RB_0LE1RF_1RE0RB_1LA0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1RD0LB_0RE1LF_1LE0LB_1RA0RG_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5198_17 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LA0LB_0RG0RE_0RA---_0LB0RE_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1RA0RB_0LG0LE_0LA---_0RB0LE_0RB1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5198_18 : ~halts (TM_from_str "1RB0LF_1LC1RD_1LA0LB_0RG0RE_0RA---_0LD1RF_0LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_1RA0RB_0LG0LE_0LA---_0RD1LF_0RB1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5198_19 : ~halts (TM_from_str "1RB0LF_1LC1RF_1RD0LB_0LD1LE_0RC1LA_1RD0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LF_1LD0RB_0RD1RE_0LC1RA_1LD0LG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5198_20 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RG_1LE1LD_0LA0LA_0LD0RE_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LG_1RE1RD_0RA0RA_0RD0LE_0LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5198_21 : ~halts (TM_from_str "1RB0LF_1RC0LA_1RD0RB_0LE1RG_---1LA_0LG0LB_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_1LD0LB_0RE1LG_---1RA_0RG0RB_0LA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5198_22 : ~halts (TM_from_str "1RB0LF_1RC0LG_1RD0RA_1LE1LG_---1LA_0LA1RD_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RG_1LD0LA_1RE1RG_---1RA_0RA1LD_0RD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5198_23 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD1RA_0LG1LE_0RC0LA_---1LG_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD1LA_0RG1RE_0LC0RA_---1RG_1LC0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5198_24 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RF_0LF0LE_0LA1LD_1RB0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LF_0RF0RE_0RA1RD_1LB0RG_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
