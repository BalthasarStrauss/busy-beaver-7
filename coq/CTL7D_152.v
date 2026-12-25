(* CTL7D_152.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 152) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_152_00 : ~halts (TM_from_str "1RB1RA_1RC1LG_1LD---_1RE0LD_0LF0LE_0RG1LD_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RG_1RD---_1LE0RD_0RF0RE_0LG1RD_1LF0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_152_01 : ~halts (TM_from_str "1RB1RA_1RC1RD_1LB1RF_0LD0LE_1RD1LF_1RG1LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LD_1RB1LF_0RD0RE_1LD1RF_1LG1RE_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_152_02 : ~halts (TM_from_str "1RB1RA_1RC1RE_0RD1RF_1RE1LF_0LE0LD_1RG1LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LE_0LD1LF_1LE1RF_0RE0RD_1LG1RD_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_152_03 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD0LE_1RF0LC_0LC0RA_0RG0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_1RD0RE_1LF0RC_0RC0LA_0LG0LD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_152_04 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD1RF_1RA0LE_1LB0LB_0RC---_1LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_1RD1LF_1LA0RE_1RB0RB_0LC---_1RG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_152_05 : ~halts (TM_from_str "1RB1RA_1RC1RG_1LD1RF_1RA0LE_1LB0LB_0RC0LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LG_1RD1LF_1LA0RE_1RB0RB_0LC0RD_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_152_06 : ~halts (TM_from_str "1RB1RB_0LC0RF_1LD1LC_1LE0LD_1RA0RD_---0RG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0RC0LF_1RD1RC_1RE0RD_1LA0LD_---0LG_0LE1LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_152_07 : ~halts (TM_from_str "1RB1RB_0RC1RD_1LD1RG_1LE0RA_0LF0LE_0RB0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LD_1RD1LG_1RE0LA_0RF0RE_0LB0RA_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_152_08 : ~halts (TM_from_str "1RB1RB_1LC0LF_---1LD_1LE1LD_1RF0LB_0RD0RG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RF_---1RD_1RE1RD_1LF0RB_0LD0LG_1LA0RF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_152_09 : ~halts (TM_from_str "1RB1RB_1LC0LF_---1RD_1LE1LD_1RF0LB_0RD0RG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RF_---1LD_1RE1RD_1LF0RB_0LD0LG_1LA0RF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_152_10 : ~halts (TM_from_str "1RB1RB_1LC0LF_1LE0RD_---1LB_1RF0LB_1RE0RG_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0RF_1RE0LD_---1RB_1LF0RB_1LE0LG_1LA1LD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_152_11 : ~halts (TM_from_str "1RB1RB_1LC0RA_1LD0LD_1LE0LG_1RF0LB_1RB0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_1RD0RD_1RE0RG_1LF0RB_1LB0LE_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_152_12 : ~halts (TM_from_str "1RB1RB_1LC0RD_0RF1LD_0LE0LC_1RA1LG_1RE1LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LD_0LF1RD_0RE0RC_1LA1RG_1LE1RE_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_152_13 : ~halts (TM_from_str "1RB1RB_1LC0RF_---0LD_1LE0LB_1LF1LG_0RA1RF_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LF_---0RD_1RE0RB_1RF1RG_0LA1LF_0RA0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_152_14 : ~halts (TM_from_str "1RB1RB_1LC0RF_1RD0LB_1LG1RE_0RC---_0LD1RA_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LF_1LD0RB_1RG1LE_0LC---_0RD1LA_0LC1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_152_15 : ~halts (TM_from_str "1RB1RB_1LC1RG_1RC0LD_1LE1RB_1LF1LB_1RA---_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LG_1LC0RD_1RE1LB_1RF1RB_1LA---_1LE0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_152_16 : ~halts (TM_from_str "1RB1RB_1LC1RG_1RD0LB_0RE0LD_0RF1RB_1RA---_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LG_1LD0RB_0LE0RD_0LF1LB_1LA---_0LE1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_152_17 : ~halts (TM_from_str "1RB1RB_1RC0LG_1RD0RA_0LD0RE_1RF---_1LB0LD_0LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RG_1LD0LA_0RD0LE_1LF---_1RB0RD_0RF1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_152_18 : ~halts (TM_from_str "1RB1RB_1RC0RE_1LD---_0LE0LD_0RF0LC_1RG0LG_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LE_1RD---_0RE0RD_0LF0RC_1LG0RG_0LA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_152_19 : ~halts (TM_from_str "1RB1RB_1RC0RE_1LD---_0LE0LD_0RF0LC_1RG0LG_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LE_1RD---_0RE0RD_0LF0RC_1LG0RG_0LA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_152_20 : ~halts (TM_from_str "1RB1RB_1RC0RE_1LD---_0LE0LD_0RF0LC_1RG1LG_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LE_1RD---_0RE0RD_0LF0RC_1LG1RG_0LA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_152_21 : ~halts (TM_from_str "1RB1RB_1RC0RE_1LD---_0LE0LD_0RF0LC_1RG1LG_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LE_1RD---_0RE0RD_0LF0RC_1LG1RG_0LA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_152_22 : ~halts (TM_from_str "1RB1RB_1RC0RE_1LD---_0LE0LD_0RF0LC_1RG1RB_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LE_1RD---_0RE0RD_0LF0RC_1LG1LB_0LA1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_152_23 : ~halts (TM_from_str "1RB1RB_1RC1RF_0RD0RA_1RE0LE_1LD0LF_1LC0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LF_0LD0LA_1LE0RE_1RD0RF_1RC0LG_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_152_24 : ~halts (TM_from_str "1RB1RB_1RC1RG_0RD0RA_1RE0LE_1LD0LF_1LC0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LG_0LD0LA_1LE0RE_1RD0RF_1RC0LA_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
