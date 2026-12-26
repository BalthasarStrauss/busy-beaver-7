(* CTL7D_1820.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1820) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1820_00 : ~halts (TM_from_str "1RB0RE_1LC0LB_0RD1LD_1LE1RF_1RA1LA_0RG1LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_0LD1RD_1RE1LF_1LA1RA_0LG1RA_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1820_01 : ~halts (TM_from_str "1RB0RE_1LC0LB_1LE1LD_1RB1LC_0RA1LF_1RA1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1RE1RD_1LB1RC_0LA1RF_1LA1RG_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1820_02 : ~halts (TM_from_str "1RB0RE_1LC0LE_0LD0LB_1RA0LF_1LB0RD_1LG---_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RE_0RD0RB_1LA0RF_1RB0LD_1RG---_1LG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1820_03 : ~halts (TM_from_str "1RB0RE_1LC0LG_0RE0LD_0LB1LD_1RA1RF_0RC---_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_0LE0RD_0RB1RD_1LA1LF_0LC---_0LD0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1820_04 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LE1LD_1LB0LA_1RF0LC_0RA0RE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_1RE1RD_1RB0RA_1LF0RC_0LA0LE_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1820_05 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LD1LB_1LA1LB_0LG0LF_1LE---_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RD1RB_1RA1RB_0RG0RF_1RE---_0LA1RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1820_06 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LE1LD_1LB1LG_1RF0LB_0RA1RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RE1RD_1RB1RG_1LF0RB_0LA1LB_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1820_07 : ~halts (TM_from_str "1RB0RE_1LC0RA_0LG0LD_1LA1RC_1LC0LF_0RA---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0RG0RD_1RA1LC_1RC0RF_0LA---_0RA0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1820_08 : ~halts (TM_from_str "1RB0RE_1LC0RA_0RA0LD_1LE1LB_1RB1LF_0LC0LG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_0LA0RD_1RE1RB_1LB1RF_0RC0RG_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1820_09 : ~halts (TM_from_str "1RB0RE_1LC0RD_0LF1LD_1RA0LF_0RG1RF_1RD0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_0RF1RD_1LA0RF_0LG1LF_1LD0RD_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1820_10 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RA1LD_1RA0LF_1RG1RF_1RC0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1LA1RD_1LA0RF_1LG1LF_1LC0RD_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1820_11 : ~halts (TM_from_str "1RB0RE_1LC0RF_1LE1LD_1RE0RF_1RG0LD_1LB0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_1RE1RD_1LE0LF_1LG0RD_1RB0RC_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1820_12 : ~halts (TM_from_str "1RB0RE_1LC0RG_0LE1LD_1RA0LF_1RA1LD_1LD0LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LG_0RE1RD_1LA0RF_1LA1RD_1RD0RC_1LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1820_13 : ~halts (TM_from_str "1RB0RE_1LC1LB_---0LD_1LE0LF_1RA1LE_1LG1LC_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_---0RD_1RE0RF_1LA1RE_1RG1RC_0RD1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1820_14 : ~halts (TM_from_str "1RB0RE_1LC1LB_0RE0LD_1LE0LF_1RA1LE_1LG1LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_0LE0RD_1RE0RF_1LA1RE_1RG1RC_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1820_15 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RF0LD_1LE0LF_1RA1LE_0LG1LC_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LF0RD_1RE0RF_1LA1RE_0RG1RC_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1820_16 : ~halts (TM_from_str "1RB0RE_1LC1LD_0RB1RB_1RF1LE_1LD0LB_---1RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RD_0LB1LB_1LF1RE_1RD0RB_---1LG_0LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1820_17 : ~halts (TM_from_str "1RB0RE_1LC1LD_0RD0LB_0RF1RA_1LB1RG_---1LE_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RD_0LD0RB_0LF1LA_1RB1LG_---1RE_1LB0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1820_18 : ~halts (TM_from_str "1RB0RE_1LC1RA_---1RD_1RF1LA_0LG0LF_1LG0LB_0RD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_---1LD_1LF1RA_0RG0RF_1RG0RB_0LD1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1820_19 : ~halts (TM_from_str "1RB0RE_1LC1RA_0LD1LB_0RA0LC_1RF0RE_0RD0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_0RD1RB_0LA0RC_1LF0LE_0LD0LG_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1820_20 : ~halts (TM_from_str "1RB0RE_1LC1RA_1LE0LD_1LE0RB_1LF0LC_0RB1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LA_1RE0RD_1RE0LB_1RF0RC_0LB1RG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1820_21 : ~halts (TM_from_str "1RB0RE_1LC1RD_1LD0LC_1RA0LD_1RB0LF_1RG0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_1RD0RC_1LA0RD_1LB0RF_1LG0LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1820_22 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_0LE1LD_1RF0LE_1RA0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD0RC_0RE1RD_1LF0RE_1LA0LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1820_23 : ~halts (TM_from_str "1RB0RE_1LC1RE_1LD0LC_0LE1LD_1RF0LE_1RA1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LE_1RD0RC_0RE1RD_1LF0RE_1LA1LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1820_24 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD0LC_1RA0LB_0RF1LG_---0LB_0RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD0RC_1LA0RB_0LF1RG_---0RB_0LB0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
