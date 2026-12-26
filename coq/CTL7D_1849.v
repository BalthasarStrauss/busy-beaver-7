(* CTL7D_1849.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1849) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1849_00 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LD1LD_1RB1LE_0LF0LC_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1RD1RD_1LB1RE_0RF0RC_1LG1LA_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1849_01 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LD1LD_1RB1LE_0LF0LC_1RG1RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1RD1RD_1LB1RE_0RF0RC_1LG1LD_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1849_02 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LE0LD_1LC1LC_1RA0LC_0LF0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1RE0RD_1RC1RC_1LA0RC_0RF0LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1849_03 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LE0LD_1LC1LC_1RA0LC_0RE1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1RE0RD_1RC1RC_1LA0RC_0LE1LG_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1849_04 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LE0LD_1LC1LC_1RA0LC_0RE1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1RE0RD_1RC1RC_1LA0RC_0LE1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1849_05 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LE1LD_1LB0LA_0RA1LG_1LC1RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1RE1RD_1RB0RA_0LA1RG_1RC1LB_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1849_06 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LF0LD_1RA0LC_0LF---_1RG0LD_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1RF0RD_1LA0RC_0RF---_1LG0RD_0LD0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1849_07 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LF1LD_1LE0LB_1RA0LA_1LG0LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1RF1RD_1RE0RB_1LA0RA_1RG0RB_---1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1849_08 : ~halts (TM_from_str "1RB1RF_1LC0RE_1LG1LD_1LA1LC_0RC0RA_1RB0LF_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1RG1RD_1RA1RC_0LC0LA_1LB0RF_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1849_09 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RD0LD_0LE0LC_1RA1RF_1RA0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1LD0RD_0RE0RC_1LA1LF_1LA0LG_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1849_10 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RE0LD_0LE0LC_1RA1RF_1RA0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1LE0RD_0RE0RC_1LA1LF_1LA0LG_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1849_11 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RE0LD_1LA0LF_1RA0LE_0RA0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1LE0RD_1RA0RF_1LA0RE_0LA0RG_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1849_12 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RF0LD_1LA1LC_0RD---_1LD1RG_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1LF0RD_1RA1RC_0LD---_1RD1LG_0RA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1849_13 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RF0LD_1LA1LC_1RF---_1LD1RG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1LF0RD_1RA1RC_1LF---_1RD1LG_1RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1849_14 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RG1LD_1LE0LA_0LF0LC_0RC---_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LE_1LG1RD_1RE0RA_0RF0RC_0LC---_1LB0LB") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1849_15 : ~halts (TM_from_str "1RB1RF_1LC0RF_---1LD_0RE1LD_0LC1LF_1RA0LG_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_---1RD_0LE1RD_0RC1RF_1LA0RG_1LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1849_16 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LD0LB_1RE0LE_1RA1LB_1RG1RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_0RD0RB_1LE0RE_1LA1RB_1LG1LD_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1849_17 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LD1LD_0LE0RG_1RF1LB_0RA0LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_0RD1RD_0RE0LG_1LF1RB_0LA0RC_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1849_18 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LE0RD_1LG1LB_1RA0LC_---0RC_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_0RE0LD_1RG1RB_1LA0RC_---0LC_1LG0LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1849_19 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LE1LD_0LC1LF_1RE0RD_0RG0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_0RE1RD_0RC1RF_1LE0LD_0LG0LA_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1849_20 : ~halts (TM_from_str "1RB1RF_1LC0RF_0RA0LD_0LE---_1LA0LA_0RC0LG_0RB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_0LA0RD_0RE---_1RA0RA_0LC0RG_0LB1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1849_21 : ~halts (TM_from_str "1RB1RF_1LC0RF_0RA0LD_1LE1LG_1LB0LB_1RB0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_0LA0RD_1RE1RG_1RB0RB_1LB0LC_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1849_22 : ~halts (TM_from_str "1RB1RF_1LC0RF_0RC0LD_1RE0LE_1LB0LD_1RG1RA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_0LC0RD_1LE0RE_1RB0RD_1LG1LA_0LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1849_23 : ~halts (TM_from_str "1RB1RF_1LC0RF_0RE0LD_1LB1LE_1LD1LA_---0RG_1RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_0LE0RD_1RB1RE_1RD1RA_---0LG_1LC1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1849_24 : ~halts (TM_from_str "1RB1RF_1LC0RF_1LD0LD_0LE0LC_1RA1LF_0RG1RC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0LF_1RD0RD_0RE0RC_1LA1RF_0LG1LC_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
