(* CTL7D_410.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 410) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_410_00 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LA0LD_1RE0LF_0LB---_0LE0RG_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_1RA0RD_1LE0RF_0RB---_0RE0LG_1RC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_410_01 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LB0RD_0RB1RE_1LA0RD_1LG---_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_1RB0LD_0LB1LE_1RA0LD_1RG---_0RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_410_02 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LC0RD_0RB1RE_1LA0RD_1LG---_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_1RC0LD_0LB1LE_1RA0LD_1RG---_0RA0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_410_03 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LD0LC_0LE1LD_1RA0LG_1LC1RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_1RD0RC_0RE1RD_1LA0RG_1RC1LE_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_410_04 : ~halts (TM_from_str "1RB0LF_1LC0RF_1RE0LD_0RB0LC_0LF1RB_1RE1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_1LE0RD_0LB0RC_0RF1LB_1LE1LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_410_05 : ~halts (TM_from_str "1RB0LF_1LC0RF_1RE1LD_0LB0LG_0RB0RA_1LD1RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_1LE1RD_0RB0RG_0LB0LA_1RD1LE_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_410_06 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LD0LB_1LE1LE_0LF---_1RG0LB_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_0RD0RB_1RE1RE_0RF---_1LG0RB_0LA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_410_07 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LF0LD_0RE0LF_1RD0RG_0LD1LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_0RF0RD_0LE0RF_1LD0LG_0RD1RC_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_410_08 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RD1RC_0LE0LA_1RF---_1LA1LD_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_0LD1LC_0RE0RA_1LF---_1RA1RD_0LB0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_410_09 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RE0LD_0RB0LF_0LF1RD_0LD1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_0LE0RD_0LB0RF_0RF1LD_0RD1RE_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_410_10 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LD1LB_1RD1LE_0LB0LF_1RG---_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1RD1RB_1LD1RE_0RB0RF_1LG---_0LA0RB") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_410_11 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LD1RC_1RE0LD_1LA1LB_0LE---_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1RD1LC_1LE0RD_1RA1RB_0RE---_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_410_12 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LF0LD_0RE---_0LC1RA_0LG1LB_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1RF0RD_0LE---_0RC1LA_0RG1RB_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_410_13 : ~halts (TM_from_str "1RB0LF_1LC0RG_1LF0LD_0RE---_1LC0RA_1LA0LE_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1RF0RD_0LE---_1RC0LA_1RA0RE_1LE1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_410_14 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RB1RD_0LE1RE_1RF0RA_1LA0LA_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1LB1LD_0RE1LE_1LF0LA_1RA0RA_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_410_15 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RD0LD_1LB1RE_0RA1RF_0LG---_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1LD0RD_1RB1LE_0LA1LF_0RG---_0LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_410_16 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RD1RD_1RB1RE_1LF0RC_1RD0LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1LD1LD_1LB1LE_1RF0LC_1LD0RA_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_410_17 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RE1LD_1LB0LC_1RG1LA_0LC---_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1LE1RD_1RB0RC_1LG1RA_0RC---_0LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_410_18 : ~halts (TM_from_str "1RB0LF_1LC1LA_---1LD_0RE0LD_1LF1RE_0RG1LB_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RA_---1RD_0LE0RD_1RF1LE_0LG1RB_1LD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_410_19 : ~halts (TM_from_str "1RB0LF_1LC1LA_0LD0LC_1RD0RE_1LF1RE_1RG1LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RA_0RD0RC_1LD0LE_1RF1LE_1LG1RB_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_410_20 : ~halts (TM_from_str "1RB0LF_1LC1LB_1LE0RD_1RA1RC_0LA0LF_1LE0RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RB_1RE0LD_1LA1LC_0RA0RF_1RE0LG_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_410_21 : ~halts (TM_from_str "1RB0LF_1LC1LB_1RF1LD_1RE1LD_0LB1LE_0RG1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RB_1LF1RD_1LE1RD_0RB1RE_0LG1LF_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_410_22 : ~halts (TM_from_str "1RB0LF_1LC1LC_1LD0LB_1RE0LC_1RA1RF_0RD1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RC_1RD0RB_1LE0RC_1LA1LF_0LD1LG_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_410_23 : ~halts (TM_from_str "1RB0LF_1LC1LD_1LE1RB_0LB1LB_0RF1RA_1RG1RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RD_1RE1LB_0RB1RB_0LF1LA_1LG1LE_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_410_24 : ~halts (TM_from_str "1RB0LF_1LC1LD_1LE1RB_0LB1LB_0RF1RA_1RG1RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RD_1RE1LB_0RB1RB_0LF1LA_1LG1LE_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
