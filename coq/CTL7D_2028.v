(* CTL7D_2028.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2028) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2028_00 : ~halts (TM_from_str "1RB1RG_1LC0LB_1RC0RD_1LC1RE_0LF0RA_1RG1LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_1LC0LD_1RC1LE_0RF0LA_1LG1RE_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2028_01 : ~halts (TM_from_str "1RB1RG_1LC0LB_1RE0RD_---1RC_1LF1RA_1LB1LF_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_1LE0LD_---1LC_1RF1LA_1RB1RF_0LB1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2028_02 : ~halts (TM_from_str "1RB1RG_1LC0LB_1RE1LD_1LB1LD_1LF1RE_0RA1LA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_1LE1RD_1RB1RD_1RF1LE_0LA1RA_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2028_03 : ~halts (TM_from_str "1RB1RG_1LC0LB_1RE1RD_1LB1LD_1LF1RE_0RA1LA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RB_1LE1LD_1RB1RD_1RF1LE_0LA1RA_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2028_04 : ~halts (TM_from_str "1RB1RG_1LC0LC_0LE0RD_1RE1LB_1RF0LD_0RA0RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_0RE0LD_1LE1RB_1LF0RD_0LA0LC_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2028_05 : ~halts (TM_from_str "1RB1RG_1LC0LC_0RD1LD_1LE0RG_0LF0LE_1RC0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_0LD1RD_1RE0LG_0RF0RE_1LC0LA_---1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2028_06 : ~halts (TM_from_str "1RB1RG_1LC0LC_0RE1LD_0LB0LB_0RA1RF_0RG---_0LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_0LE1RD_0RB0RB_0LA1LF_0LG---_0RE1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2028_07 : ~halts (TM_from_str "1RB1RG_1LC0LC_0RE1LD_0LB0RC_0RA1RF_0RG---_0LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_0LE1RD_0RB0LC_0LA1LF_0LG---_0RE1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2028_08 : ~halts (TM_from_str "1RB1RG_1LC0LC_0RE1LD_1RC0LB_0RA1RF_0RG---_0LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_0LE1RD_1LC0RB_0LA1LF_0LG---_0RE1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2028_09 : ~halts (TM_from_str "1RB1RG_1LC0LC_1LD0LD_1RE0LE_1LF1LA_---1LC_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1RD0RD_1LE0RE_1RF1RA_---1RC_1LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2028_10 : ~halts (TM_from_str "1RB1RG_1LC0LC_1LD0LD_1RE0LE_1LF1LA_---1LC_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1RD0RD_1LE0RE_1RF1RA_---1RC_1LC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2028_11 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RD0LB_0RA0LE_1RC0RF_1RE0RC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1LD0RB_0LA0RE_1LC0LF_1LE0LC_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2028_12 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RD0LB_0RA0LE_1RC0RF_1RE0RF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1LD0RB_0LA0RE_1LC0LF_1LE0LF_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2028_13 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RD0LB_0RA0LE_1RC0RF_1RE0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1LD0RB_0LA0RE_1LC0LF_1LE0LG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2028_14 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RD0LB_1RE0RC_1LB0RF_1RA---_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1LD0RB_1LE0LC_1RB0LF_1LA---_1LC1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2028_15 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RD0LC_1RE0RC_0RA1LF_0LB0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1LD0RC_1LE0LC_0LA1RF_0RB0RE_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2028_16 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RD1LB_0RG1RE_---0RF_0RC0RG_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1LD1RB_0LG1LE_---0LF_0LC0LG_1RB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2028_17 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RD1LB_1LF1LE_0RA1RE_---1RB_0RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1LD1RB_1RF1RE_0LA1LE_---1LB_0LF1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2028_18 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RD1RC_1LE0RA_1RB0LF_1LC0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1LD1LC_1RE0LA_1LB0RF_1RC0RE_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2028_19 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RD1RC_1LE0RA_1RB0LF_1LC0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1LD1LC_1RE0LA_1LB0RF_1RC0RE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2028_20 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RD1RC_1LE0RA_1RF0LF_1LC0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1LD1LC_1RE0LA_1LF0RF_1RC0RE_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2028_21 : ~halts (TM_from_str "1RB1RG_1LC0LC_1RF0LD_1RD1LE_1RE0LB_1RA0RF_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RC_1LF0RD_1LD1RE_1LE0RB_1LA0LF_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2028_22 : ~halts (TM_from_str "1RB1RG_1LC0LD_0LD0LC_0LE1LB_1RE1RF_0RA1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_0RD0RC_0RE1RB_1LE1LF_0LA1LA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2028_23 : ~halts (TM_from_str "1RB1RG_1LC0LD_0LE1LD_1LB1RF_0RA1LF_0RG1LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_0RE1RD_1RB1LF_0LA1RF_0LG1RA_---0LD") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2028_24 : ~halts (TM_from_str "1RB1RG_1LC0LD_0RA0LD_1RE0RB_0LF---_1LC1LF_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_0LA0RD_1LE0LB_0RF---_1RC1RF_1LD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
