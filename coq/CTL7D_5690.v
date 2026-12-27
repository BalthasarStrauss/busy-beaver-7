(* CTL7D_5690.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5690) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5690_00 : ~halts (TM_from_str "1RB1RD_1LB1LC_1RA0LD_0RG0LE_0RF1LE_---1RD_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RB1RC_1LA0RD_0LG0RE_0LF1RE_---1LD_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5690_01 : ~halts (TM_from_str "1RB1RD_1LC1LG_0LC1RA_0LE0RF_0RB0RE_1LG1LE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RG_0RC1LA_0RE0LF_0LB0LE_1RG1RE_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5690_02 : ~halts (TM_from_str "1RB1RD_1LC1RC_0RA0RD_---1RE_1LF0RE_1LG1LB_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LC_0LA0LD_---1LE_1RF0LE_1RG1RB_0RF1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5690_03 : ~halts (TM_from_str "1RB1RD_1LC1RF_1LE0LD_0LE---_0RB0LG_0RA1RF_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_1RE0RD_0RE---_0LB0RG_0LA1LF_0LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5690_04 : ~halts (TM_from_str "1RB1RD_1RC0RG_1LD0RE_---1LE_0LF0LE_0RB1LF_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC0LG_1RD0LE_---1RE_0RF0RE_0LB1RF_1LA1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5690_05 : ~halts (TM_from_str "1RB1RE_0LC1LG_0RA0LD_1LE1LF_1LC1RA_---0LG_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1RG_0LA0RD_1RE1RF_1RC1LA_---0RG_1RA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5690_06 : ~halts (TM_from_str "1RB1RE_0RC0LB_1LD1RG_0LA0LD_0RF---_1LB0LF_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0RB_1RD1LG_0RA0RD_0LF---_1RB0RF_1LC0LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5690_07 : ~halts (TM_from_str "1RB1RE_1LC1LA_0LF1LD_0RE---_0RB0RE_1LG0LF_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RA_0RF1RD_0LE---_0LB0LE_1RG0RF_0RA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5690_08 : ~halts (TM_from_str "1RB1RE_1LC1RE_1LD0LC_1LA0LE_1RA0RF_0RD0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LE_1RD0RC_1RA0RE_1LA0LF_0LD0LG_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5690_09 : ~halts (TM_from_str "1RB1RE_1RC0RF_0RD1LC_0LE0RB_1LF1LB_1RG0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0LF_0LD1RC_0RE0LB_1RF1RB_1LG0RF_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5690_10 : ~halts (TM_from_str "1RB1RF_0LB1RC_1LD1LC_0RE0LC_---0RA_1RA0RG_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RB1LC_1RD1RC_0LE0RC_---0LA_1LA0LG_1LE1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5690_11 : ~halts (TM_from_str "1RB1RF_0LC0LE_0RA1LD_1LB0LD_0RC1RE_1RG1LE_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0RE_0LA1RD_1RB0RD_0LC1LE_1LG1RE_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5690_12 : ~halts (TM_from_str "1RB1RF_0LC0RD_1LF1LA_0RE1LE_0LB1RA_0RG1LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0RC0LD_1RF1RA_0LE1RE_0RB1LA_0LG1RB_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5690_13 : ~halts (TM_from_str "1RB1RF_0RC0RE_1LD1RG_0LE0LC_1LF0RC_0RA0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_0LC0LE_1RD1LG_0RE0RC_1RF0LC_0LA0RD_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5690_14 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LA1LD_1LE0LG_0RB0LB_1RB1LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LA_0RA1RD_1RE0RG_0LB0RB_1LB1RD_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5690_15 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LD0LD_0LE0LC_1RA0LB_1RG---_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1RD0RD_0RE0RC_1LA0RB_1LG---_1LG0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5690_16 : ~halts (TM_from_str "1RB1RF_1LC0RF_---0LD_1LE1LG_0LF0LE_1RA0LB_0RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_---0RD_1RE1RG_0RF0RE_1LA0RB_0LC0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5690_17 : ~halts (TM_from_str "1RB1RF_1LC1LC_0LA1LD_1LE0RG_0RF0LD_---1RA_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RC_0RA1RD_1RE0LG_0LF0RD_---1LA_1RB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5690_18 : ~halts (TM_from_str "1RB1RF_1LC1LE_1RD0LB_0LG1RE_0RA0RC_0RD1LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_1LD0RB_0RG1LE_0LA0LC_0LD1RE_1RA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5690_19 : ~halts (TM_from_str "1RB1RF_1LC1RA_1LA0LD_0LC1LE_---1LC_1LF0LG_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LA_1RA0RD_0RC1RE_---1RC_1RF0RG_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5690_20 : ~halts (TM_from_str "1RB1RF_1RC1LE_1LD0RG_0RE0LD_1LC0RF_---1RC_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_1RD0LG_0LE0RD_1RC0LF_---1LC_1LA1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5690_21 : ~halts (TM_from_str "1RB1RF_1RC1RE_1LD1RC_1LE0LC_0RA0RB_1RG0RE_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1LE_1RD1LC_1RE0RC_0LA0LB_1LG0LE_---1LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5690_22 : ~halts (TM_from_str "1RB1RG_0RC1RA_1LD0LG_0LE0RD_1LF0LD_0RB0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LA_1RD0RG_0RE0LD_1RF0RD_0LB0RE_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5690_23 : ~halts (TM_from_str "1RB1RG_0RC1RB_1LD1RA_0LE0LD_0RF0LF_0RG0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LB_1RD1LA_0RE0RD_0LF0RF_0LG0RA_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5690_24 : ~halts (TM_from_str "1RB1RG_0RC1RD_0RD1RA_1LE0RD_1LF1LB_0LE1LB_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LD_0LD1LA_1RE0LD_1RF1RB_0RE1RB_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
