(* CTL7D_1765.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1765) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1765_00 : ~halts (TM_from_str "1RB1LB_0RC1LF_1RD0RB_1RE0RD_0LB0LE_1LG1LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RF_1LD0LB_1LE0LD_0RB0RE_1RG1RA_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1765_01 : ~halts (TM_from_str "1RB1LB_0RC1LF_1RD1LE_1RE0RD_0LB0LE_1LG1LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1RF_1LD1RE_1LE0LD_0RB0RE_1RG1RA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1765_02 : ~halts (TM_from_str "1RB1LB_0RC1RF_1RD0RG_1LE1LD_0LF1LC_0RA0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC1LF_1LD0LG_1RE1RD_0RF1RC_0LA0RE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1765_03 : ~halts (TM_from_str "1RB1LB_1LA1LC_1LF0RD_1RC0RE_0RG0LC_1RC0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RA1RC_1RF0LD_1LC0LE_0LG0RC_1LC0RB_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1765_04 : ~halts (TM_from_str "1RB1LB_1LC1LG_---1LD_1RE0LD_1RE0RF_1LA1RF_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RG_---1RD_1LE0RD_1LE0LF_1RA1LF_1LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1765_05 : ~halts (TM_from_str "1RB1LB_1LC1RE_0LD1LD_0RA0LC_1LA0RF_0RG1RB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LE_0RD1RD_0LA0RC_1RA0LF_0LG1LB_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1765_06 : ~halts (TM_from_str "1RB1LB_1LC1RG_0LD0LC_1RE1RB_0RD0RF_0RG---_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LG_0RD0RC_1LE1LB_0LD0LF_0LG---_1LA0LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1765_07 : ~halts (TM_from_str "1RB1LB_1RC0LA_1LA0RD_0LB0RE_0RF0LA_0LG0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RA_1RA0LD_0RB0LE_0LF0RA_0RG0LG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1765_08 : ~halts (TM_from_str "1RB1LB_1RC0LE_1LD0RF_---0LB_1LB1LG_0RA1RD_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RE_1RD0LF_---0RB_1RB1RG_0LA1LD_1RE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1765_09 : ~halts (TM_from_str "1RB1LB_1RC1LD_1RD0RA_1RE0LF_1LF1RD_0LA1LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RD_1LD0LA_1LE0RF_1RF1LD_0RA1RG_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1765_10 : ~halts (TM_from_str "1RB1LB_1RC1LF_0RD0RE_1LB---_1LD1RG_0LA0LA_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1RF_0LD0LE_1RB---_1RD1LG_0RA0RA_0LA1LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1765_11 : ~halts (TM_from_str "1RB1LB_1RC1RE_0RD0RG_1LD1RE_1RB0LF_0RC0LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC1LE_0LD0LG_1RD1LE_1LB0RF_0LC0RA_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1765_12 : ~halts (TM_from_str "1RB1LC_0LA0LG_0LD1LB_1RE0LD_0RF---_1LG1RF_0RD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0RG_0RD1RB_1LE0RD_0LF---_1RG1LF_0LD1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1765_13 : ~halts (TM_from_str "1RB1LC_0LA0RD_0LD1LC_1RE0LE_1RF0LG_1LC0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LD_0RD1RC_1LE0RE_1LF0RG_1RC0RB_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1765_14 : ~halts (TM_from_str "1RB1LC_0LA0RD_1LA1LD_1LF0RE_0RC1RG_0LE---_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LD_1RA1RD_1RF0LE_0LC1LG_0RE---_1RC0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1765_15 : ~halts (TM_from_str "1RB1LC_0LA0RE_0LD1LF_1LA0LD_1LA1RE_1LG0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LE_0RD1RF_1RA0RD_1RA1LE_1RG0RA_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1765_16 : ~halts (TM_from_str "1RB1LC_0LA0RE_1LD1LA_1RA1LF_1RC0RC_1LG0LC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LE_1RD1RA_1LA1RF_1LC0LC_1RG0RC_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1765_17 : ~halts (TM_from_str "1RB1LC_0LA0RF_1RD0LA_1RG0LE_0LF1LA_0RD---_0RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LF_1LD0RA_1LG0RE_0RF1RA_0LD---_0LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1765_18 : ~halts (TM_from_str "1RB1LC_0LA1LC_0LD1LC_1RE0LE_0RF1LG_1LA1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RC_0RD1RC_1LE0RE_0LF1RG_1RA1LE_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1765_19 : ~halts (TM_from_str "1RB1LC_0LA1LF_1RD0LB_1RE0RC_1LC1LF_1LG1RD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RF_1LD0RB_1LE0LC_1RC1RF_1RG1LD_---1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1765_20 : ~halts (TM_from_str "1RB1LC_0LA1LF_1RD1RD_1RE0RC_1LB0LC_1LG0LB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1RF_1LD1LD_1LE0LC_1RB0RC_1RG0RB_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1765_21 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LA0LA_0RG1RE_0LF1LB_0RB1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RA0RA_0LG1LE_0RF1RB_0LB1LF_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1765_22 : ~halts (TM_from_str "1RB1LC_0LC0RD_0LF1LA_1RE0RG_0RB---_0LG0RB_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LD_0RF1RA_1LE0LG_0LB---_0RG0LB_1RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1765_23 : ~halts (TM_from_str "1RB1LC_0LC1LE_1LA0LD_1LC0LG_---0RF_0RD1RF_0LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC1RE_1RA0RD_1RC0RG_---0LF_0LD1LF_0RE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1765_24 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LA0RE_1RC0LF_1RB0LF_1LE0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LD_1RA0LE_1LC0RF_1LB0RF_1RE0RG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
