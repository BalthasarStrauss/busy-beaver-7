(* CTL7D_1308.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1308) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1308_00 : ~halts (TM_from_str "1RB1RA_0LC1LA_---1LD_1LE1LG_1RF0LD_1RB0RE_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1RA_---1RD_1RE1RG_1LF0RD_1LB0LE_0RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1308_01 : ~halts (TM_from_str "1RB1RA_0LC1LA_---1LD_1RB1LE_1RG0LF_1LE1LG_0LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1RA_---1RD_1LB1RE_1LG0RF_1RE1RG_0RC0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1308_02 : ~halts (TM_from_str "1RB1RA_0LC1LB_---1LD_0LE0LD_1LF1RG_1RG1LA_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1RB_---1RD_0RE0RD_1RF1LG_1LG1RA_1LE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1308_03 : ~halts (TM_from_str "1RB1RA_0LC1LF_1RC0RD_1LE---_0LB1LF_0LG0RA_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1RF_1LC0LD_1RE---_0RB1RF_0RG0LA_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1308_04 : ~halts (TM_from_str "1RB1RA_0LC1LG_---1RD_1LE0LD_0RF0LD_1RG1RE_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1RG_---1LD_1RE0RD_0LF0RD_1LG1LE_1LA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1308_05 : ~halts (TM_from_str "1RB1RA_0LC1RC_0RA1LD_0LE0LG_1LF---_0LC1LG_1LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LC_0LA1RD_0RE0RG_1RF---_0RC1RG_1RC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1308_06 : ~halts (TM_from_str "1RB1RA_0LC1RC_0RA1LD_1LE0LF_0LC---_1LC1LG_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LC_0LA1RD_1RE0RF_0RC---_1RC1RG_0RC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1308_07 : ~halts (TM_from_str "1RB1RA_0LC1RC_0RA1LD_1LE0LF_1RB---_1LC1LG_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LC_0LA1RD_1RE0RF_1LB---_1RC1RG_0RC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1308_08 : ~halts (TM_from_str "1RB1RA_0LC1RC_0RA1LD_1LE0LF_1RD---_1LC1LG_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LC_0LA1RD_1RE0RF_1LD---_1RC1RG_0RC1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1308_09 : ~halts (TM_from_str "1RB1RA_0LC1RD_1LF1LD_1LE0LC_0LB0LG_0RA1LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LD_1RF1RD_1RE0RC_0RB0RG_0LA1RC_---1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1308_10 : ~halts (TM_from_str "1RB1RA_0LC1RD_1LF1LD_1LE0LC_0LB0RA_1LG1LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LD_1RF1RD_1RE0RC_0RB0LA_1RG1RC_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1308_11 : ~halts (TM_from_str "1RB1RA_0LC1RD_1LG1LD_1LE0LC_0LF0RA_1LB---_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LD_1RG1RD_1RE0RC_0RF0LA_1RB---_0LA1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1308_12 : ~halts (TM_from_str "1RB1RA_0LC1RE_0LF1LD_1LA0LC_0LE0RA_0RG1LF_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LE_0RF1RD_1RA0RC_0RE0LA_0LG1RF_---0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1308_13 : ~halts (TM_from_str "1RB1RA_0LC1RE_0LF1LD_1LA0LC_0LE0RA_1RG1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LE_0RF1RD_1RA0RC_0RE0LA_1LG1RF_---0RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1308_14 : ~halts (TM_from_str "1RB1RA_0LC1RE_1LA1LD_1LC0LF_1LA0RB_0LG0LC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LE_1RA1RD_1RC0RF_1RA0LB_0RG0RC_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1308_15 : ~halts (TM_from_str "1RB1RA_0LC1RE_1LA1LD_1LC0LF_1LA0RB_1LG0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LE_1RA1RD_1RC0RF_1RA0LB_1RG0RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1308_16 : ~halts (TM_from_str "1RB1RA_0LC1RE_1LD1LC_0RB0LD_0RG1LF_---0LE_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LE_1RD1RC_0LB0RD_0LG1RF_---0RE_1LD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1308_17 : ~halts (TM_from_str "1RB1RA_0LC1RE_1LD1RC_0LE1LB_1RF0RG_1LA---_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LE_1RD1LC_0RE1RB_1LF0LG_1RA---_1RC0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1308_18 : ~halts (TM_from_str "1RB1RA_0LC1RE_1LE1LD_1LC0RF_0RA1RG_---1LB_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LE_1RE1RD_1RC0LF_0LA1LG_---1RB_1LD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1308_19 : ~halts (TM_from_str "1RB1RA_0LC1RE_1RB1LD_1LC0LC_0RF1LA_---1RG_0RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LE_1LB1RD_1RC0RC_0LF1RA_---1LG_0LC0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1308_20 : ~halts (TM_from_str "1RB1RA_0LC1RE_1RB1LD_1LC0LC_0RF1LA_---1RG_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LE_1LB1RD_1RC0RC_0LF1RA_---1LG_1RC0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1308_21 : ~halts (TM_from_str "1RB1RA_0LC1RE_1RB1LD_1LC0LC_0RF1LA_---1RG_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LE_1LB1RD_1RC0RC_0LF1RA_---1LG_1RC1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1308_22 : ~halts (TM_from_str "1RB1RA_0LC1RE_1RB1LD_1LC0LC_0RF1RA_---1RG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LE_1LB1RD_1RC0RC_0LF1LA_---1LG_1RC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1308_23 : ~halts (TM_from_str "1RB1RA_0LC1RF_0RD0LD_1LE0LB_1RA1LG_1LD0RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LF_0LD0RD_1RE0RB_1LA1RG_1RD0LC_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1308_24 : ~halts (TM_from_str "1RB1RA_0LC1RF_1RF1LD_1RA1LE_0RG0LC_1LC0RD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1LF_1LF1RD_1LA1RE_0LG0RC_1RC0LD_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
