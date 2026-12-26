(* CTL7D_1400.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1400) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1400_00 : ~halts (TM_from_str "1RB0RE_1RC1LE_1RD0RG_1LA1RA_1RA0LF_1LE0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1RE_1LD0LG_1RA1LA_1LA0RF_1RE0RE_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1400_01 : ~halts (TM_from_str "1RB0RE_1RC1RG_0LD0RA_0LF1LC_1RC0LE_1LE0LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LG_0RD0LA_0RF1RC_1LC0RE_1RE0RB_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1400_02 : ~halts (TM_from_str "1RB0RE_1RC1RG_1LD---_1LF0RA_1RD0LE_1LG0LG_1LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LG_1RD---_1RF0LA_1LD0RE_1RG0RG_1RE1RD") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1400_03 : ~halts (TM_from_str "1RB0RF_0LC---_0LD1LC_1RE1RF_1RA0RD_1RG1LE_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_0RD1RC_1LE1LF_1LA0LD_1LG1RE_1LD0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1400_04 : ~halts (TM_from_str "1RB0RF_0LC---_0RD0LC_1RE1RA_1LC1LE_1RG1RF_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_0LD0RC_1LE1LA_1RC1RE_1LG1LF_1LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1400_05 : ~halts (TM_from_str "1RB0RF_0LC0RD_0LE1LD_1RE1LC_1RA1RE_0RG0LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0LD_0RE1RD_1LE1RC_1LA1LE_0LG0RB_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1400_06 : ~halts (TM_from_str "1RB0RF_0LC1RC_1RG1RD_1LE---_1LF0LF_1RA0LE_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LC_1LG1LD_1RE---_1RF0RF_1LA0RE_1LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1400_07 : ~halts (TM_from_str "1RB0RF_0LC1RE_1LD1LC_1LA0LG_1RB1RA_1LB0LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_1RD1RC_1RA0RG_1LB1LA_1RB0RC_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1400_08 : ~halts (TM_from_str "1RB0RF_0RC---_0RD1LE_1RE0RE_1LF0RA_1RD0LG_0LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_0LD1RE_1LE0LE_1RF0LA_1LD0RG_0RE0RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1400_09 : ~halts (TM_from_str "1RB0RF_0RC---_1LD1RE_1LE0LG_1RA0LD_1LB0RD_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1RD1LE_1RE0RG_1LA0RD_1RB0LD_1RD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1400_10 : ~halts (TM_from_str "1RB0RF_0RC0LC_1LD1RE_1LB0LC_0RB1RA_0RB0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RC_1RD1LE_1RB0RC_0LB1LA_0LB0LG_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1400_11 : ~halts (TM_from_str "1RB0RF_0RC0RA_0LC1RD_1RE1LB_1LF---_1LC0LG_1LA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_0RC1LD_1LE1RB_1RF---_1RC0RG_1RA1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1400_12 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD---_1LE0LE_1RB0LD_1LG0LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD---_1RE0RE_1LB0RD_1RG0RD_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1400_13 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD0RA_1LE1LG_1RE1LF_1LC0LA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD0LA_1RE1RG_1LE1RF_1RC0RA_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1400_14 : ~halts (TM_from_str "1RB0RF_0RC0RC_0RD0RG_1LE0LC_1LF0LD_1RA0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LC_0LD0LG_1RE0RC_1RF0RD_1LA0RE_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1400_15 : ~halts (TM_from_str "1RB0RF_0RC0RC_1LD1RA_1LE1LA_1LB0LD_0RG0LA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LC_1RD1LA_1RE1RA_1RB0RD_0LG0RA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1400_16 : ~halts (TM_from_str "1RB0RF_0RC0RC_1LD1RA_1LE1LA_1RA0LD_1RG1LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LC_1RD1LA_1RE1RA_1LA0RD_1LG1RA_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1400_17 : ~halts (TM_from_str "1RB0RF_0RC1LC_1RD1RE_1LB0LD_0RA1RF_0RB1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RC_1LD1LE_1RB0RD_0LA1LF_0LB1RG_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1400_18 : ~halts (TM_from_str "1RB0RF_0RC1RA_1LD0LE_0LE0RE_1LA1LE_1RG0LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LA_1RD0RE_0RE0LE_1RA1RE_1LG0RC_---0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1400_19 : ~halts (TM_from_str "1RB0RF_0RC1RB_1LD0LE_1LE0LC_1RF1LD_1RA0RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LB_1RD0RE_1RE0RC_1LF1RD_1LA0LG_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1400_20 : ~halts (TM_from_str "1RB0RF_1LC0LF_1RA0RD_0LG1LE_1LB---_1LG0LG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_1LA0LD_0RG1RE_1RB---_1RG0RG_0LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1400_21 : ~halts (TM_from_str "1RB0RF_1LC0LF_1RD0LB_---1LE_1LA1LE_1RA1RG_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RF_1LD0RB_---1RE_1RA1RE_1LA1LG_0LA0LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1400_22 : ~halts (TM_from_str "1RB0RF_1LC0RA_1LD0LC_1LE1RC_1RB0LD_0RD0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1RD0RC_1RE1LC_1LB0RD_0LD0LG_0RF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1400_23 : ~halts (TM_from_str "1RB0RF_1LC0RB_1RA0LD_0LE0LF_0RC1LG_1RC1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LB_1LA0RD_0RE0RF_0LC1RG_1LC1RD_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1400_24 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LD0LB_1LA1RC_1LB1RA_0RG1LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RD0RB_1RA1LC_1RB1LA_0LG1RA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
