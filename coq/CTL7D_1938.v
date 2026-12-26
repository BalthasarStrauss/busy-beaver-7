(* CTL7D_1938.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1938) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1938_00 : ~halts (TM_from_str "1RB0RC_1LC0RA_0RE0LD_1LE1LC_1LF0LE_1RB0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LA_0LE0RD_1RE1RC_1RF0RE_1LB0RG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1938_01 : ~halts (TM_from_str "1RB0RC_1LC0RB_0LC1LD_1RE1LF_1RA0RE_1LC1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LB_0RC1RD_1LE1RF_1LA0LE_1RC1RG_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1938_02 : ~halts (TM_from_str "1RB0RC_1LC0RB_1LG0RD_0RF0LE_1LD1RC_---1RA_0LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LB_1RG0LD_0LF0RE_1RD1LC_---1LA_0RC0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1938_03 : ~halts (TM_from_str "1RB0RC_1LC0RC_0RF1LD_0LE---_0LF1LF_1RG1LE_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LC_0LF1RD_0RE---_0RF1RF_1LG1RE_0LA1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1938_04 : ~halts (TM_from_str "1RB0RC_1LC0RF_0LE1RD_0RG1RC_0LF1LE_1RA0LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_0RE1LD_0LG1LC_0RF1RE_1LA0RF_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1938_05 : ~halts (TM_from_str "1RB0RC_1LC0RF_1LE1RD_0RB0LD_1LD0LB_---1RG_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_1RE1LD_0LB0RD_1RD0RB_---1LG_0RG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1938_06 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RA0LD_1LC1LE_0RF0RE_1LD0LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_1LA0RD_1RC1RE_0LF0LE_1RD0RF_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1938_07 : ~halts (TM_from_str "1RB0RC_1LC1LA_0LG1RD_0RB1LE_---0LF_1RD0LD_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1RA_0RG1LD_0LB1RE_---0RF_1LD0RD_1LB0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1938_08 : ~halts (TM_from_str "1RB0RC_1LC1RA_0RG0LD_0RE0LG_1LF1RF_0LC---_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_0LG0RD_0LE0RG_1RF1LF_0RC---_1RA1RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1938_09 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RA1LD_0LC0LE_0LF0LB_---1LG_1LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1LA1RD_0RC0RE_0RF0RB_---1RG_1RB0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1938_10 : ~halts (TM_from_str "1RB0RC_1RC---_1LA0RD_0LE1LD_1RF0LF_1RG1LC_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RA0LD_0RE1RD_1LF0RF_1LG1RC_1RD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1938_11 : ~halts (TM_from_str "1RB0RC_1RC---_1LD1RG_1RF0LE_1RB0LD_1LG1RG_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RD1LG_1LF0RE_1LB0RD_1RG1LG_1LA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1938_12 : ~halts (TM_from_str "1RB0RC_1RC1LD_1LB0RE_---0LE_1LF1LB_1LG0RD_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1RD_1RB0LE_---0RE_1RF1RB_1RG0LD_1LA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1938_13 : ~halts (TM_from_str "1RB0RD_0LC0LB_1RG1LD_1RE1LC_1LA1LF_1RD0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RB_1LG1RD_1LE1RC_1RA1RF_1LD0RF_---1LA") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1938_14 : ~halts (TM_from_str "1RB0RD_0LC1LB_1LD1LC_1RA1RE_1RF0LE_1RD1RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC1RB_1RD1RC_1LA1LE_1LF0RE_1LD1LG_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1938_15 : ~halts (TM_from_str "1RB0RD_0RC0LE_1LD1RF_1LE1RA_0LF0LB_1RG0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0RE_1RD1LF_1RE1LA_0RF0RB_1LG0RA_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1938_16 : ~halts (TM_from_str "1RB0RD_1LC---_0RD1RA_1LB1RE_0RC1RF_1RG1LF_1LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_0LD1LA_1RB1LE_0LC1LF_1LG1RF_1RE0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1938_17 : ~halts (TM_from_str "1RB0RD_1LC---_1RE0RA_1LB0LF_1RC0LD_0LE1LG_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC---_1LE0LA_1RB0RF_1LC0RD_0RE1RG_1LE0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1938_18 : ~halts (TM_from_str "1RB0RD_1LC0LD_1LF1RD_0RC1LE_1RA0LB_1LG---_1LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RD_1RF1LD_0LC1RE_1LA0RB_1RG---_1RE1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1938_19 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RB1LD_1LB0LG_0LD1RF_0RF0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RE_1LB1RD_1RB0RG_0RD1LF_0LF0LA_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1938_20 : ~halts (TM_from_str "1RB0RD_1LC0LF_1LA0LD_1RE0LE_0RB1LG_0RD1RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RF_1RA0RD_1LE0RE_0LB1RG_0LD1LB_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1938_21 : ~halts (TM_from_str "1RB0RD_1LC0LG_1RE1RA_1LE1RA_0LF0RA_---0LB_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RG_1LE1LA_1RE1LA_0RF0LA_---0RB_1RD0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1938_22 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LF1LD_0RE1RB_---1LB_0LG0LC_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LA_1RF1RD_0LE1LB_---1RB_0RG0RC_1RA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1938_23 : ~halts (TM_from_str "1RB0RD_1LC0RB_0LC1RA_1LD0LE_1LA1LF_---0LG_0LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LB_0RC1LA_1RD0RE_1RA1RF_---0RG_0RE1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1938_24 : ~halts (TM_from_str "1RB0RD_1LC0RC_0RG1RA_1LE1RA_1LF1LF_0LA0LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_0LG1LA_1RE1LA_1RF1RF_0RA0RE_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
