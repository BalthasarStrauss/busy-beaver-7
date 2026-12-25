(* CTL7D_820.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 820) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_820_00 : ~halts (TM_from_str "1RB1LA_0LB0RC_1LD1RC_1LE0LF_1RA0LD_0LG1RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RB0LC_1RD1LC_1RE0RF_1LA0RD_0RG1LD_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_820_01 : ~halts (TM_from_str "1RB1LA_0LB1RC_1RD0LE_0LA0RG_---1LF_1RA0LC_1RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RB1LC_1LD0RE_0RA0LG_---1RF_1LA0RC_1LD0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_820_02 : ~halts (TM_from_str "1RB1LA_0LC0LB_0LE1RD_1LB1RA_1RE0RF_0RA1RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0RB_0RE1LD_1RB1LA_1LE0LF_0LA1LG_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_820_03 : ~halts (TM_from_str "1RB1LA_0LC0LB_1RC0LD_1LE1RG_0LF---_1LA0LA_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0RB_1LC0RD_1RE1LG_0RF---_1RA0RA_0LD1LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_820_04 : ~halts (TM_from_str "1RB1LA_0LC0LB_1RC0RD_1LE1RD_0LF1RC_0LG0LA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0RB_1LC0LD_1RE1LD_0RF1LC_0RG0RA_0RB---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_820_05 : ~halts (TM_from_str "1RB1LA_0LC0LB_1RC1RD_1RE0RG_1LF---_1RB0LA_0LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0RB_1LC1LD_1LE0LG_1RF---_1LB0RA_0RF1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_820_06 : ~halts (TM_from_str "1RB1LA_0LC0LB_1RC1RD_1RE0RG_1LF---_1RD0LA_0LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0RB_1LC1LD_1LE0LG_1RF---_1LD0RA_0RF1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_820_07 : ~halts (TM_from_str "1RB1LA_0LC0LC_---1RD_1LE1RG_1LA0LF_1RG0LG_0RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0RC_---1LD_1RE1LG_1RA0RF_1LG0RG_0LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_820_08 : ~halts (TM_from_str "1RB1LA_0LC0LD_---1LA_0LA0LE_1RF0LF_1RG1LB_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0RD_---1RA_0RA0RE_1LF0RF_1LG1RB_0LD0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_820_09 : ~halts (TM_from_str "1RB1LA_0LC0LF_1LB0RD_1RE---_0RB1RG_1RB0LA_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0RF_1RB0LD_1LE---_0LB1LG_1LB0RA_1LE0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_820_10 : ~halts (TM_from_str "1RB1LA_0LC0LG_1LD1RD_1RE1LB_1RF0LA_0RG---_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0RG_1RD1LD_1LE1RB_1LF0RA_0LG---_1LC0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_820_11 : ~halts (TM_from_str "1RB1LA_0LC0LG_1RC0RD_1LE1RD_0LF1RC_1LA0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0RG_1LC0LD_1RE1LD_0RF1LC_1RA0RA_---0RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_820_12 : ~halts (TM_from_str "1RB1LA_0LC0LG_1RF1LD_1RE0LB_0RC0RD_1LA0LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0RG_1LF1RD_1LE0RB_0LC0LD_1RA0RD_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_820_13 : ~halts (TM_from_str "1RB1LA_0LC0RA_---1LD_1LE0LB_0LF0LE_1RG1RB_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LA_---1RD_1RE0RB_0RF0RE_1LG1LB_1LF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_820_14 : ~halts (TM_from_str "1RB1LA_0LC0RA_---1LD_1LE1LF_0RD1RC_1RG0LG_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LA_---1RD_1RE1RF_0LD1LC_1LG0RG_0RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_820_15 : ~halts (TM_from_str "1RB1LA_0LC0RA_1LD1LC_0RB1LE_1RF0LF_0LG0LC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LA_1RD1RC_0LB1RE_1LF0RF_0RG0RC_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_820_16 : ~halts (TM_from_str "1RB1LA_0LC0RA_1LE1RD_1RC0RG_1LF0LE_1LA0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LA_1RE1LD_1LC0LG_1RF0RE_1RA0RF_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_820_17 : ~halts (TM_from_str "1RB1LA_0LC0RC_0RE0LD_1RA1LE_0LF0LA_1RG1RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LC_0LE0RD_1LA1RE_0RF0RA_1LG1LD_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_820_18 : ~halts (TM_from_str "1RB1LA_0LC0RE_---1LD_1RA1LF_0LD1RE_0LA1LG_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LE_---1RD_1LA1RF_0RD1LE_0RA1RG_0RC0LA") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_820_19 : ~halts (TM_from_str "1RB1LA_0LC0RE_0LD1LC_0RA0LE_1RF0RG_1RD---_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LE_0RD1RC_0LA0RE_1LF0LG_1LD---_0RB0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_820_20 : ~halts (TM_from_str "1RB1LA_0LC0RE_0LD1LC_0RA0LE_1RF0RG_1RD---_0LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LE_0RD1RC_0LA0RE_1LF0LG_1LD---_0RB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_820_21 : ~halts (TM_from_str "1RB1LA_0LC0RE_1LD1LC_1RE0LG_0RF1RE_1RA0LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LE_1RD1RC_1LE0RG_0LF1LE_1LA0RB_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_820_22 : ~halts (TM_from_str "1RB1LA_0LC0RE_1RE0RD_1RC0RG_1LE0LF_1RA0LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LE_1LE0LD_1LC0LG_1RE0RF_1LA0RA_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_820_23 : ~halts (TM_from_str "1RB1LA_0LC0RF_1RE0LD_1LC0LB_1RF0RC_1RG---_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LF_1LE0RD_1RC0RB_1LF0LC_1LG---_0LA1LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_820_24 : ~halts (TM_from_str "1RB1LA_0LC0RF_1RE1LD_1LC0LA_0RA1LF_1LG0LC_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0LF_1LE1RD_1RC0RA_0LA1RF_1RG0RC_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
