(* CTL7D_5942.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5942) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5942_00 : ~halts (TM_from_str "1RB1LG_1LC1RD_0RB0LC_1RB1RE_1LF0RF_---0LA_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LD_0LB0RC_1LB1LE_1RF0LF_---0RA_1LC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5942_01 : ~halts (TM_from_str "1RB1LG_1LC1RF_0LB0LD_0LE1RE_1LA0RB_1RD0RF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_0RB0RD_0RE1LE_1RA0LB_1LD0LF_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5942_02 : ~halts (TM_from_str "1RB1LG_1RC0LA_1RD1LD_0RE0RD_1LF0LB_0LA---_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RA_1LD1RD_0LE0LD_1RF0RB_0RA---_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5942_03 : ~halts (TM_from_str "1RB1LG_1RC0RA_0RD1LE_1RE0RG_0LC0LF_1LC1LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LA_0LD1RE_1LE0LG_0RC0RF_1RC1RA_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5942_04 : ~halts (TM_from_str "1RB1RA_0LC0LE_1LG0RD_1LE1RF_1LF1RD_1LB0RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0RE_1RG0LD_1RE1LF_1RF1LD_1RB0LC_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5942_05 : ~halts (TM_from_str "1RB1RA_0RC0LD_1LC1LD_1LE1LF_1RE0RA_0RE0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RD_1RC1RD_1RE1RF_1LE0LA_0LE0RG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5942_06 : ~halts (TM_from_str "1RB1RA_0RC1LB_1RD0RA_1RE1LF_0LD0LE_0LG1LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC1RB_1LD0LA_1LE1RF_0RD0RE_0RG1RE_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5942_07 : ~halts (TM_from_str "1RB1RA_1LC0LD_1RF1LD_0RA1LE_1LG0LB_---0RC_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_1LF1RD_0LA1RE_1RG0RB_---0LC_0LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5942_08 : ~halts (TM_from_str "1RB1RA_1LC0LD_1RF1LD_0RA1LE_1LG0LB_---0RC_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_1LF1RD_0LA1RE_1RG0RB_---0LC_0LC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5942_09 : ~halts (TM_from_str "1RB1RA_1LC0LE_1LD0LD_0RA0LF_---1RF_1LG1RB_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_1RD0RD_0LA0RF_---1LF_1RG1LB_1RB0LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5942_10 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LE1LD_1LB1LF_1LA---_1LG0LG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RE1RD_1RB1RF_1RA---_1RG0RG_0LA0RD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5942_11 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB1LD_0LE0LF_0RF---_1LC0LG_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB1RD_0RE0RF_0LF---_1RC0RG_1RB1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5942_12 : ~halts (TM_from_str "1RB1RA_1LC0RB_0LF1LD_0LE1LF_0RE1RA_0LG0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_0RF1RD_0RE1RF_0LE1LA_0RG0RD_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5942_13 : ~halts (TM_from_str "1RB1RA_1LC0RD_1RA1LD_1RE1LF_---0LF_0LG0LB_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1LA1RD_1LE1RF_---0RF_0RG0RB_0LA0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5942_14 : ~halts (TM_from_str "1RB1RA_1LC0RG_1LD1LB_1RE0RA_---0RF_0RG0RD_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_1RD1RB_1LE0LA_---0LF_0LG0LD_1RG0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5942_15 : ~halts (TM_from_str "1RB1RA_1LC1LE_0LF0LD_0RE0LC_1RA0LF_0RA0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_0RF0RD_0LE0RC_1LA0RF_0LA0RG_---0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5942_16 : ~halts (TM_from_str "1RB1RA_1LC1LE_1LF0LD_1RE0LC_0LF0RA_1RG0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_1RF0RD_1LE0RC_0RF0LA_1LG0LB_---0RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5942_17 : ~halts (TM_from_str "1RB1RA_1LC1LG_0LF0LD_1RE0LC_0LE0RB_0RA0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_0RF0RD_1LE0RC_0RE0LB_0LA0RG_---0LA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5942_18 : ~halts (TM_from_str "1RB1RA_1LC1RA_0LG0LD_1RE1LF_0RA---_1LB0LC_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LA_0RG0RD_1LE1RF_0LA---_1RB0RC_0RE0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5942_19 : ~halts (TM_from_str "1RB1RA_1LC1RE_0LA0LD_0LE0LF_1RC0RA_0RE0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_0RA0RD_0RE0RF_1LC0LA_0LE0RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5942_20 : ~halts (TM_from_str "1RB1RA_1LC1RF_---1LD_0RE1LG_0RA1LA_1RE0LD_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_---1RD_0LE1RG_0LA1RA_1LE0RD_0RB0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5942_21 : ~halts (TM_from_str "1RB1RA_1LC1RF_1LF1RD_1LE0RD_0LE1LC_0RA0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_1RF1LD_1RE0LD_0RE1RC_0LA0LG_---0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5942_22 : ~halts (TM_from_str "1RB1RA_1LC1RG_0RB1LD_0RE1LF_---0RA_0LG0LF_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LG_0LB1RD_0LE1RF_---0LA_0RG0RF_1RC0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5942_23 : ~halts (TM_from_str "1RB1RA_1LC1RG_1LE0LD_0RB0LC_1RF1LG_---0LG_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LG_1RE0RD_0LB0RC_1LF1RG_---0RG_0RE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5942_24 : ~halts (TM_from_str "1RB1RA_1RC0LB_0RD1RG_1LE1RD_1LF0RA_---1LB_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RB_0LD1LG_1RE1LD_1RF0LA_---1RB_0LE1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
