(* CTL7D_3010.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3010) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3010_00 : ~halts (TM_from_str "1RB0RF_1LC1RG_1RA0LD_1RE0LA_1RA1LD_1LD0RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_1LA0RD_1LE0RA_1LA1RD_1RD0LC_---1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3010_01 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0RE_1LE0LD_0LF1LE_1RG0LF_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD0LE_1RE0RD_0RF1RE_1LG0RF_1LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3010_02 : ~halts (TM_from_str "1RB0RF_1RC0LC_1LD0RG_---0LE_0LF1RC_1RA0LC_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RC_1RD0LG_---0RE_0RF1LC_1LA0RC_0RA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3010_03 : ~halts (TM_from_str "1RB0RF_1RC0LD_1LD1RB_1LE1LC_1RA1LG_1RD1RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_1RD1LB_1RE1RC_1LA1RG_1LD1LA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3010_04 : ~halts (TM_from_str "1RB0RF_1RC0LE_0RD0LC_1RE1RA_1LC1LE_---1RG_1RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_0LD0RC_1LE1LA_1RC1RE_---1LG_1LB1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3010_05 : ~halts (TM_from_str "1RB0RF_1RC0LG_0RD0RA_1LE---_1LF1RA_1LB0LE_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RG_0LD0LA_1RE---_1RF1LA_1RB0RE_1LE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3010_06 : ~halts (TM_from_str "1RB0RF_1RC0LG_1LD1RA_1LE0LD_1LF1LE_0RB0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RG_1RD1LA_1RE0RD_1RF1RE_0LB0RD_1LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3010_07 : ~halts (TM_from_str "1RB0RF_1RC0RD_0LD0RG_0LF0RE_1LC---_1RA0LC_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LD_0RD0LG_0RF0LE_1RC---_1LA0RC_0RA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3010_08 : ~halts (TM_from_str "1RB0RF_1RC0RG_1RD0LC_1LE0RE_1RA1LC_---0RG_1LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1LD0RC_1RE0LE_1LA1RC_---0LG_1RG1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3010_09 : ~halts (TM_from_str "1RB0RF_1RC1LC_0LD0RE_---1LE_1LF0LB_0LG1LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RC_0RD0LE_---1RE_1RF0RB_0RG1RF_1LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3010_10 : ~halts (TM_from_str "1RB0RF_1RC1LC_1LD1RA_1LE0LD_0LF1LE_1RG1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RC_1RD1LA_1RE0RD_0RF1RE_1LG1RB_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3010_11 : ~halts (TM_from_str "1RB0RF_1RC1RD_0LD0RG_0LF0RE_1LC---_1RA0LC_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LD_0RD0LG_0RF0LE_1RC---_1LA0RC_0RA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3010_12 : ~halts (TM_from_str "1RB0RF_1RC1RG_1RD---_1LE1RA_1RG1LA_0LE0LF_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LG_1LD---_1RE1LA_1LG1RA_0RE0RF_1RE0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3010_13 : ~halts (TM_from_str "1RB0RG_0LC0LB_0RG1LD_1LE0LE_0RF---_1LF1LB_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RB_0LG1RD_1RE0RE_0LF---_1RF1RB_1LA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3010_14 : ~halts (TM_from_str "1RB0RG_0LC0LE_0RA1LD_1LB0RA_0LC1LF_0LG---_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RE_0LA1RD_1RB0LA_0RC1RF_0RG---_1LC1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3010_15 : ~halts (TM_from_str "1RB0RG_0LC0LG_---0RD_1LE0LA_1RF1LE_1RD1LB_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RG_---0LD_1RE0RA_1LF1RE_1LD1RB_1LF0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3010_16 : ~halts (TM_from_str "1RB0RG_0LC0RE_1LE0LD_1RE---_1RF0RF_1LG0RA_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LE_1RE0RD_1LE---_1LF0LF_1RG0LA_1RB0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3010_17 : ~halts (TM_from_str "1RB0RG_0LC0RF_1LE0RD_0RB0LD_1LD1RE_0LA1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LF_1RE0LD_0LB0RD_1RD1LE_0RA1LA_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3010_18 : ~halts (TM_from_str "1RB0RG_0LC1RE_1LA1LD_0LC1LG_1RF0RB_---0RA_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LE_1RA1RD_0RC1RG_1LF0LB_---0LA_1LA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3010_19 : ~halts (TM_from_str "1RB0RG_0RC---_0RD1LG_1LE1LF_1LC1LE_1LG0LD_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_0LD1RG_1RE1RF_1RC1RE_1RG0RD_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3010_20 : ~halts (TM_from_str "1RB0RG_0RC---_1LD1RA_1LE0LE_1RF0LD_0RC1LF_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD1LA_1RE0RE_1LF0RD_0LC1RF_1LF0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3010_21 : ~halts (TM_from_str "1RB0RG_0RC0LG_1RD0RF_1RE1LB_1LC0LA_---1LE_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RG_1LD0LF_1LE1RB_1RC0RA_---1RE_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3010_22 : ~halts (TM_from_str "1RB0RG_0RC0RE_0LD---_1LE1LG_1LF0LE_0RA0LD_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LE_0RD---_1RE1RG_1RF0RE_0LA0RD_1RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3010_23 : ~halts (TM_from_str "1RB0RG_0RC1RA_0LD0RF_1LE0LF_1LA0LF_1LC1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_0RD0LF_1RE0RF_1RA0RF_1RC1RC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3010_24 : ~halts (TM_from_str "1RB0RG_0RC1RA_1LD1RF_0LE1LE_1RF0LD_1RA0RF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_1RD1LF_0RE1RE_1LF0RD_1LA0LF_0RD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
