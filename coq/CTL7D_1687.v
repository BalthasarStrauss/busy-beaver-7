(* CTL7D_1687.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1687) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1687_00 : ~halts (TM_from_str "1RB0LB_1LA1LC_1RD0LC_1RE0RF_0RA1RF_0RG---_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA1RC_1LD0RC_1LE0LF_0LA1LF_0LG---_0RC1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1687_01 : ~halts (TM_from_str "1RB0LB_1LC0LA_0LD1LB_1RE1RG_1LF---_1RB1RD_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RA_0RD1RB_1LE1LG_1RF---_1LB1LD_1LF0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1687_02 : ~halts (TM_from_str "1RB0LB_1LC0LD_1LD0RA_0RE0LA_1RC1RF_1RC1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RD_1RD0LA_0LE0RA_1LC1LF_1LC1LG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1687_03 : ~halts (TM_from_str "1RB0LB_1LC0LE_1RD0RA_0LC1RE_1LA1RF_1RG---_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RE_1LD0LA_0RC1LE_1RA1LF_1LG---_0LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1687_04 : ~halts (TM_from_str "1RB0LB_1LC0RF_---0LD_1LE0LD_0LF0LD_1RA0RG_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_---0RD_1RE0RD_0RF0RD_1LA0LG_1RG0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1687_05 : ~halts (TM_from_str "1RB0LB_1LC1LD_---1LA_0LA1RE_1RG1RF_0RD1RD_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RD_---1RA_0RA1LE_1LG1LF_0LD1LD_0LD0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1687_06 : ~halts (TM_from_str "1RB0LB_1LC1LF_---0LD_1RE0LA_1RF0LC_1LD0RG_1RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RF_---0RD_1LE0RA_1LF0RC_1RD0LG_1LE1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1687_07 : ~halts (TM_from_str "1RB0LB_1LC1LG_1LD0LC_0RE1LB_---1RF_1RA0LG_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RG_1RD0RC_0LE1RB_---1LF_1LA0RG_1RB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1687_08 : ~halts (TM_from_str "1RB0LB_1LC1RA_0LE1LD_1RC1LE_0LF0LC_0RG1LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LA_0RE1RD_1LC1RE_0RF0RC_0LG1RB_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1687_09 : ~halts (TM_from_str "1RB0LB_1LC1RD_---0LD_1RE0LA_0RF0LG_1LG1RE_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LD_---0RD_1LE0RA_0LF0RG_1RG1LE_1RA1RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1687_10 : ~halts (TM_from_str "1RB0LB_1LC1RD_1LF1LA_1LE1RE_0RC0RA_0LG---_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LD_1RF1RA_1RE1LE_0LC0LA_0RG---_1LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1687_11 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RG0LD_1RA0LA_0RF---_0LG1RC_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1LG0RD_1LA0RA_0LF---_0RG1LC_1LB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1687_12 : ~halts (TM_from_str "1RB0LB_1LC1RF_0LD0LC_1RD1RE_1LE0LB_0RG---_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_0RD0RC_1LD1LE_1RE0RB_0LG---_0LE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1687_13 : ~halts (TM_from_str "1RB0LB_1LC1RF_1LG1LD_1RE0RG_---0RF_1RB1LA_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_1RG1RD_1LE0LG_---0LF_1LB1RA_1LD0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1687_14 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD1LD_1LE0RF_0LB---_1RG1RE_0LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD1RD_1RE0LF_0RB---_1LG1LE_0RC0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1687_15 : ~halts (TM_from_str "1RB0LB_1RC0LA_1RD0RF_1LE0RB_---1LB_0RG1RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1LD0LF_1RE0LB_---1RB_0LG1LA_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1687_16 : ~halts (TM_from_str "1RB0LB_1RC0LG_0LD1RA_1RE1LD_---0RF_1RC1LC_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_0RD1LA_1LE1RD_---0LF_1LC1RC_0RE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1687_17 : ~halts (TM_from_str "1RB0LB_1RC0LG_1LD0LF_0LA0RE_0RC1LC_---0RA_0LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_1RD0RF_0RA0LE_0LC1RC_---0LA_0RE0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1687_18 : ~halts (TM_from_str "1RB0LB_1RC0LG_1RD0LE_1LE0RA_0LB1LF_1LC1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RG_1LD0RE_1RE0LA_0RB1RF_1RC1RC_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1687_19 : ~halts (TM_from_str "1RB0LB_1RC0RA_0RD---_1LE1RG_1LF0LF_0RD0LE_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LA_0LD---_1RE1LG_1RF0RF_0LD0RE_1LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1687_20 : ~halts (TM_from_str "1RB0LB_1RC0RA_1RD---_1RE0LF_1LF0RG_1RB0LE_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LA_1LD---_1LE0RF_1RF0LG_1LB0RE_0RD0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1687_21 : ~halts (TM_from_str "1RB0LB_1RC0RE_1LD1RG_1LE0LD_0RF0LA_1LB0LF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LE_1RD1LG_1RE0RD_0LF0RA_1RB0RF_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1687_22 : ~halts (TM_from_str "1RB0LB_1RC1LA_1RD0LA_1LE0RA_1LB1LF_---1LG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_1LD0RA_1RE0LA_1RB1RF_---1RG_0LC0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1687_23 : ~halts (TM_from_str "1RB0LB_1RC1LB_0RD1RG_1RE---_1RF0LA_1LB1RA_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_0LD1LG_1LE---_1LF0RA_1RB1LA_0LC0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1687_24 : ~halts (TM_from_str "1RB0LB_1RC1LE_1LD0LG_0LA0LE_1LC0RF_1LC1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RE_1RD0RG_0RA0RE_1RC0LF_1RC1RD_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
