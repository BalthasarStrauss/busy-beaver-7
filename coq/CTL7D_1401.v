(* CTL7D_1401.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1401) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1401_00 : ~halts (TM_from_str "1RB0RF_1LC0RF_---0LD_1LE1LB_0RA0LA_1RA0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_---0RD_1RE1RB_0LA0RA_1LA0RG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1401_01 : ~halts (TM_from_str "1RB0RF_1LC0RF_---0LD_1LE1LG_1RB1RG_1RA0LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_---0RD_1RE1RG_1LB1LG_1LA0RG_1RF0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1401_02 : ~halts (TM_from_str "1RB0RF_1LC1LG_0LA1RD_0RB1LE_---0LF_1RG0LD_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RG_0RA1LD_0LB1RE_---0RF_1LG0RD_0LC1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1401_03 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LA1LD_0RE0LC_1RG0LB_1RB1RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RA1RD_0LE0RC_1LG0RB_1LB1LD_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1401_04 : ~halts (TM_from_str "1RB0RF_1LC1RA_1LD0LC_0LE1LG_1RF---_1RA0RD_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_1RD0RC_0RE1RG_1LF---_1LA0LD_1LC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1401_05 : ~halts (TM_from_str "1RB0RF_1LC1RC_1RA0LD_0LE0LF_0LC---_1LB0RG_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LC_1LA0RD_0RE0RF_0RC---_1RB0LG_1RE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1401_06 : ~halts (TM_from_str "1RB0RF_1LC1RC_1RA0LD_0LE0LG_1LC1RB_1RA---_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LC_1LA0RD_0RE0RG_1RC1LB_1LA---_0RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1401_07 : ~halts (TM_from_str "1RB0RF_1LC1RD_1LA0LC_0RE1RG_0RF1LE_1RA0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LD_1RA0RC_0LE1LG_0LF1RE_1LA0RA_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1401_08 : ~halts (TM_from_str "1RB0RF_1LC1RD_1RE1LA_0RG1RE_1LF0LE_0RB1LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LD_1LE1RA_0LG1LE_1RF0RE_0LB1RC_0LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1401_09 : ~halts (TM_from_str "1RB0RF_1LC1RE_1RE0LD_1LC0LC_1RA0RC_1RG---_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1LE0RD_1RC0RC_1LA0LC_1LG---_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1401_10 : ~halts (TM_from_str "1RB0RF_1LC1RG_0LE0LD_1RE1LC_1RA0RB_0RE---_0RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LG_0RE0RD_1LE1RC_1LA0LB_0LE---_0LC0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1401_11 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1RA_1LE0LE_0RC0LF_0LD1RG_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD1LA_1RE0RE_0LC0RF_0RD1LG_0LC1RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1401_12 : ~halts (TM_from_str "1RB0RF_1RC0LG_0RD0RA_1RE1LA_1LF---_1LB1LF_0LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RG_0LD0LA_1LE1RA_1RF---_1RB1RF_0RD0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1401_13 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1RA_0LE0LD_1LA1LE_0RG1LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1LA_0RE0RD_1RA1RE_0LG1RB_0LB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1401_14 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1RB_1LG1LE_---1LF_1LA0LC_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD1LB_1RG1RE_---1RF_1RA0RC_0RF0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1401_15 : ~halts (TM_from_str "1RB0RF_1RC0RD_1LD0LE_1RA0LC_1LC1LC_1LA1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LD_1RD0RE_1LA0RC_1RC1RC_1RA1LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1401_16 : ~halts (TM_from_str "1RB0RF_1RC0RG_0LD0RD_0LF1RE_1LF0RC_1RA0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_0RD0LD_0RF1LE_1RF0LC_1LA0RE_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1401_17 : ~halts (TM_from_str "1RB0RF_1RC1LE_1LD1RA_1LE0LD_1LB1LE_0RG1LB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RE_1RD1LA_1RE0RD_1RB1RE_0LG1RB_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1401_18 : ~halts (TM_from_str "1RB0RF_1RC1LG_1LD0RA_---1LE_1RC0LB_1RD0LA_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RG_1RD0LA_---1RE_1LC0RB_1LD0RA_0RD1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1401_19 : ~halts (TM_from_str "1RB0RF_1RC1LG_1RD0RD_0RE1RE_1LF0RA_0LB0LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RG_1LD0LD_0LE1LE_1RF0LA_0RB0RD_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1401_20 : ~halts (TM_from_str "1RB0RG_0LB1LC_0RD1RA_1RF1RE_1RC---_1LG0LF_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RB1RC_0LD1LA_1LF1LE_1LC---_1RG0RF_1LB0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1401_21 : ~halts (TM_from_str "1RB0RG_0LC---_1RE0LD_0LC1LE_1LF1RF_1RA1LC_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC---_1LE0RD_0RC1RE_1RF1LF_1LA1RC_1LE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1401_22 : ~halts (TM_from_str "1RB0RG_0LC0LA_1RE0RD_0LB0RB_1RF---_0RG1LC_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RA_1LE0LD_0RB0LB_1LF---_0LG1RC_1RD1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1401_23 : ~halts (TM_from_str "1RB0RG_0LC1RF_1LD1LC_1RD1LE_---1LA_0LF1RA_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LF_1RD1RC_1LD1RE_---1RA_0RF1LA_1RB0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1401_24 : ~halts (TM_from_str "1RB0RG_0RC0LC_1LD0LF_0LE---_0RC1LE_1RA1LF_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RC_1RD0RF_0RE---_0LC1RE_1LA1RF_1RB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
