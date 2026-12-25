(* CTL7D_747.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 747) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_747_00 : ~halts (TM_from_str "1RB0RF_1RC0LF_1RD0RA_0RE---_1LF0RF_1LB0LG_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RF_1LD0LA_0LE---_1RF0LF_1RB0RG_1RF0LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_747_01 : ~halts (TM_from_str "1RB0RF_1RC0LF_1RD1RB_1LE1RA_1LB1LE_1LE0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RF_1LD1LB_1RE1LA_1RB1RE_1RE0LG_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_747_02 : ~halts (TM_from_str "1RB0RF_1RC0LG_1LD---_0LG1LE_1RA1RF_1RE1LG_0RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RG_1RD---_0RG1RE_1LA1LF_1LE1RG_0LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_747_03 : ~halts (TM_from_str "1RB0RF_1RC0LG_1LD0LF_1RA0LE_1LB1LE_1LD1RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RG_1RD0RF_1LA0RE_1RB1RE_1RD1LD_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_747_04 : ~halts (TM_from_str "1RB0RF_1RC0LG_1RD0LC_1RE1LG_1LF0RA_---1RB_1RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RG_1LD0RC_1LE1RG_1RF0LA_---1LB_1LB1RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_747_05 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD0RA_1RE0LE_1LD0LF_1LC0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_0LD0LA_1LE0RE_1RD0RF_1RC0LG_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_747_06 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD0RA_1RE0LE_1LD0LF_1LC1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_0LD0LA_1LE0RE_1RD0RF_1RC1LG_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_747_07 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD0RA_1RE0LE_1LD0LF_1LC1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_0LD0LA_1LE0RE_1RD0RF_1RC1LG_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_747_08 : ~halts (TM_from_str "1RB0RF_1RC0RA_0RD1RC_1RE---_1LF1RB_1LG1LF_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_0LD1LC_1LE---_1RF1LB_1RG1RF_1LE0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_747_09 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD0LB_1LE1LC_1RB0LG_1RD1RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD0RB_1RE1RC_1LB0RG_1LD1LA_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_747_10 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD0LD_1RB0LE_1RG1LC_1LG---_0RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD0RD_1LB0RE_1LG1RC_1RG---_0LG0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_747_11 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD0LG_0RE1LG_1LE1RA_---1LC_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1LD0RG_0LE1RG_1RE1LA_---1RC_1RA0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_747_12 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD0RG_0LE1RB_1LC1LE_1LE1RE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1LD0LG_0RE1LB_1RC1RE_1RE1LE_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_747_13 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD0RG_1LE0LB_0LA0LF_1LA0LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1LD0LG_1RE0RB_0RA0RF_1RA0RE_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_747_14 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD0RG_1LE1LA_0LA0LF_1LA0LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1LD0LG_1RE1RA_0RA0RF_1RA0RE_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_747_15 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD1RG_1LE0LB_0LA0LF_1LA0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1LD1LG_1RE0RB_0RA0RF_1RA0RE_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_747_16 : ~halts (TM_from_str "1RB0RF_1RC0RB_1RD0RA_1LE0LD_1RB0LD_0RA1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LB_1LD0LA_1RE0RD_1LB0RD_0LA1LG_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_747_17 : ~halts (TM_from_str "1RB0RF_1RC0RC_0LD0RG_1RF0LE_---0RF_1LG0LC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LC_0RD0LG_1LF0RE_---0LF_1RG0RC_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_747_18 : ~halts (TM_from_str "1RB0RF_1RC0RC_0LD1RD_1LG1RE_1LF---_0LD0LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LC_0RD1LD_1RG1LE_1RF---_0RD0RF_1LG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_747_19 : ~halts (TM_from_str "1RB0RF_1RC0RC_1LD0LE_1LE1RD_0RA1LC_---1RG_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LC_1RD0RE_1RE1LD_0LA1RC_---1LG_0LD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_747_20 : ~halts (TM_from_str "1RB0RF_1RC0RC_1LD0LG_1RE0LD_0LA0RA_0LC---_0LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LC_1RD0RG_1LE0RD_0RA0LA_0RC---_0RC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_747_21 : ~halts (TM_from_str "1RB0RF_1RC0RC_1LD0RE_1RA1LC_1RC0LF_0LC1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LC_1RD0LE_1LA1RC_1LC0RF_0RC1LG_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_747_22 : ~halts (TM_from_str "1RB0RF_1RC0RC_1LD1RA_1LA0LE_0RC1LF_1RA0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LC_1RD1LA_1RA0RE_0LC1RF_1LA0RG_1RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_747_23 : ~halts (TM_from_str "1RB0RF_1RC0RC_1LD1RA_1LA0LE_0RG1LF_1RA0LG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LC_1RD1LA_1RA0RE_0LG1RF_1LA0RG_1RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_747_24 : ~halts (TM_from_str "1RB0RF_1RC0RC_1LD1RA_1LA1LE_0LA0LD_1RG0LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LC_1RD1LA_1RA1RE_0RA0RD_1LG0RA_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
