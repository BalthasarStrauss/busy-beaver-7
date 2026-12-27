(* CTL7D_5262.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5262) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5262_00 : ~halts (TM_from_str "1RB0LA_0RC0RA_1LD1RG_0LE1LA_0LA1LF_0LA0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_1RD1LG_0RE1RA_0RA1RF_0RA0RE_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5262_01 : ~halts (TM_from_str "1RB0LA_0RC0RA_1LD1RG_1RE1LA_0LA1LF_0LA0LE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LA_1RD1LG_1LE1RA_0RA1RF_0RA0RE_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5262_02 : ~halts (TM_from_str "1RB0LA_1LB1RC_0LD1RD_1LE0RG_0LA0LF_0LA1LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB1LC_0RD1LD_1RE0LG_0RA0RF_0RA1RE_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5262_03 : ~halts (TM_from_str "1RB0LA_1LC0RE_---1LD_1LA1LD_1RG0RF_0RC0LD_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_---1RD_1RA1RD_1LG0LF_0LC0RD_1RA0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5262_04 : ~halts (TM_from_str "1RB0LA_1LC0RE_0LG0LD_1RE0LA_1RF0RB_---0RB_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LE_0RG0RD_1LE0RA_1LF0LB_---0LB_1RG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5262_05 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RD_1RG0LE_1RF1LF_0LA0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LD_1LG0RE_1LF1RF_0RA0RE_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5262_06 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RF_0LA0LE_0LG1LD_1RB---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LF_0RA0RE_0RG1RD_1LB---_0RA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5262_07 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RF_0RF0LE_0LA1LD_0RG1LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LF_0LF0RE_0RA1RD_0LG1RE_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5262_08 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RG_---0LE_1RF1LF_0LA0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LG_---0RE_1LF1RF_0RA0RE_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5262_09 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RG_0LA1LE_1RA0RF_---0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LG_0RA1RE_1LA0LF_---0RC_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5262_10 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RG_0LA1RE_0LE1LF_0LA0LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LG_0RA1LE_0RE1RF_0RA0RD_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5262_11 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RG_1LF0LE_1RD1LD_0RA1RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LG_1RF0RE_1LD1RD_0LA1LA_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5262_12 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RG_0LA0LE_0LA0RF_0LC0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LG_0RA0RE_0RA0LF_0RC0LA_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5262_13 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD1RG_1RF0LE_0LA0RF_0LC1LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD1LG_1LF0RE_0RA0LF_0RC1RE_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5262_14 : ~halts (TM_from_str "1RB0LB_0LC0LA_1RD1RC_1LB1RE_0RE1RF_0RG---_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RA_1LD1LC_1RB1LE_0LE1LF_0LG---_1LB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5262_15 : ~halts (TM_from_str "1RB0LB_0RC0LG_1RD1RG_1LD1LE_1LF1LE_1LA0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RG_1LD1LG_1RD1RE_1RF1RE_1RA0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5262_16 : ~halts (TM_from_str "1RB0LB_1LC0RC_1RF0LD_1LE0LG_0LC1LB_0RB0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LC_1LF0RD_1RE0RG_0RC1RB_0LB0LA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5262_17 : ~halts (TM_from_str "1RB0LB_1LC0RC_1RF0LD_1LE1LG_0LC1LB_0RB0RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LC_1LF0RD_1RE1RG_0RC1RB_0LB0LA_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5262_18 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LF0LD_1RA0LG_1RF0LC_0RD0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1RF0RD_1LA0RG_1LF0RC_0LD0LE_1RE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5262_19 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RA0LD_1LE1LF_1RF0LG_0RC0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1LA0RD_1RE1RF_1LF0RG_0LC0LE_1RF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5262_20 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LF1LD_0RE0LA_1LE1RA_0LG0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1RF1RD_0LE0RA_1RE1LA_0RG0LD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5262_21 : ~halts (TM_from_str "1RB0LB_1LC1LB_0RD1LA_---1LE_1RF0RA_1RG0RE_0LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RB_0LD1RA_---1RE_1LF0LA_1LG0LE_0RE1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5262_22 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LA1LD_0RA1LB_0LG0RF_1RE1RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1RA1RD_0LA1RB_0RG0LF_1LE1LB_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5262_23 : ~halts (TM_from_str "1RB0LB_1RC0RA_1RD0RA_1LE0RF_1LB0LE_0RG---_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LA_1LD0LA_1RE0LF_1RB0RE_0LG---_1RB0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5262_24 : ~halts (TM_from_str "1RB0LB_1RC1LF_1RD1RF_1LE1LD_1RC1LE_0LD0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RF_1LD1LF_1RE1RD_1LC1RE_0RD0LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
