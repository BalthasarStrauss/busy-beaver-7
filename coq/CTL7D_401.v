(* CTL7D_401.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 401) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_401_00 : ~halts (TM_from_str "1RB0LF_0RC1LE_1RD---_1LB0RE_0LB1RA_0LG0LG_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_1LD---_1RB0LE_0RB1LA_0RG0RG_0RE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_401_01 : ~halts (TM_from_str "1RB0LF_0RC1LE_1RD0RF_1LB1LG_0LA1LE_1RC0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_1LD0LF_1RB1RG_0RA1RE_1LC0RB_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_401_02 : ~halts (TM_from_str "1RB0LF_0RC1LF_1LC1RD_1RG0RE_---1LA_1LD0LA_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RF_1RC1LD_1LG0LE_---1RA_1RD0RA_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_401_03 : ~halts (TM_from_str "1RB0LF_0RC1LF_1LC1RD_1RG1RE_---1LF_1LD0LA_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RF_1RC1LD_1LG1LE_---1RF_1RD0RA_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_401_04 : ~halts (TM_from_str "1RB0LF_0RC1LF_1RD0LA_0RE0RF_1LC1LE_1LG0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RF_1LD0RA_0LE0LF_1RC1RE_1RG0RE_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_401_05 : ~halts (TM_from_str "1RB0LF_0RC1LF_1RD1RG_1LE0RF_1RB1LF_0LE0RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RF_1LD1LG_1RE0LF_1LB1RF_0RE0LA_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_401_06 : ~halts (TM_from_str "1RB0LF_0RC1LG_0RD0LA_1LE0RB_1LF---_0RF1LA_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RG_0LD0RA_1RE0LB_1RF---_0LF1RA_0RE1RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_401_07 : ~halts (TM_from_str "1RB0LF_0RC1LG_0RD0LA_1LE0RB_1LF---_1RB1LA_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RG_0LD0RA_1RE0LB_1RF---_1LB1RA_0RE1RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_401_08 : ~halts (TM_from_str "1RB0LF_0RC1LG_0RD0LF_1LE0RB_1LF---_1RB1LA_0LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RG_0LD0RF_1RE0LB_1RF---_1LB1RA_0RE1RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_401_09 : ~halts (TM_from_str "1RB0LF_0RC1RA_0LD0RB_0LE1LF_1RD1LA_1LG1LD_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_0RD0LB_0RE1RF_1LD1RA_1RG1RD_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_401_10 : ~halts (TM_from_str "1RB0LF_0RC1RA_0LD0RE_1RE0RG_1LA1LF_1RD0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_0RD0LE_1LE0LG_1RA1RF_1LD0RE_1LB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_401_11 : ~halts (TM_from_str "1RB0LF_0RC1RA_0RD0LA_1LC1RE_1RD1RA_0LG0RF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_0LD0RA_1RC1LE_1LD1LA_0RG0LF_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_401_12 : ~halts (TM_from_str "1RB0LF_0RC1RA_0RD0LA_1LC1RE_1RD1RA_1LG1LA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_0LD0RA_1RC1LE_1LD1LA_1RG1RA_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_401_13 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LD1RG_0LE0LE_1RB1LE_1RC1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RD1LG_0RE0RE_1LB1RE_1LC1RF_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_401_14 : ~halts (TM_from_str "1RB0LF_0RC1RA_1RD0RD_1LE0LG_0LF0LE_1LA0LC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1LD0LD_1RE0RG_0RF0RE_1RA0RC_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_401_15 : ~halts (TM_from_str "1RB0LF_0RC1RA_1RD0RG_1LE1RD_0LF0LE_1LA0LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1LD0LG_1RE1LD_0RF0RE_1RA0RC_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_401_16 : ~halts (TM_from_str "1RB0LF_0RC1RB_0LC0RD_0LE0RA_1LA1RA_1LG0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_0RC0LD_0RE0LA_1RA1LA_1RG0LG_1RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_401_17 : ~halts (TM_from_str "1RB0LF_0RC1RB_0LD0RD_0RE1RB_1LF---_1LG0LC_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_0RD0LD_0LE1LB_1RF---_1RG0RC_1RA0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_401_18 : ~halts (TM_from_str "1RB0LF_0RC1RB_0LD1RF_1LE0LG_0LA0LC_0RB0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_0RD1LF_1RE0RG_0RA0RC_0LB0RD_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_401_19 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RB_0LE---_0RF0LB_1LG0LC_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD0LB_0RE---_0LF0RB_1RG0RC_1RA0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_401_20 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RB_0LE---_0RF0LB_1LG0LC_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD0LB_0RE---_0LF0RB_1RG0RC_1RA0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_401_21 : ~halts (TM_from_str "1RB0LF_0RC1RB_1LD0RG_0LE---_1LF0LB_0LA1LC_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LB_1RD0LG_0RE---_1RF0RB_0RA1RC_0LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_401_22 : ~halts (TM_from_str "1RB0LF_0RC1RC_1RD1LA_0RE0RC_1RF0RE_1LG1LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LC_1LD1RA_0LE0LC_1LF0LE_1RG1RC_---1RE") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_401_23 : ~halts (TM_from_str "1RB0LF_0RC1RD_0LD---_0RE0RG_1LF1RA_0LG1LA_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_0RD---_0LE0LG_1RF1LA_0RG1RA_1RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_401_24 : ~halts (TM_from_str "1RB0LF_0RC1RD_0RD1RC_0LE1RA_0LF---_0LG1LF_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_0LD1LC_0RE1LA_0RF---_0RG1RF_1LC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
