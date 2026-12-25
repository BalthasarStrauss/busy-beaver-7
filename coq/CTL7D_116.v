(* CTL7D_116.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 116) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_116_00 : ~halts (TM_from_str "1RB0RG_1LC1LE_0RD0LB_1RA1RC_1LF1LC_1RF0LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RE_0LD0RB_1LA1LC_1RF1RC_1LF0RE_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_116_01 : ~halts (TM_from_str "1RB0RG_1LC1LE_0RD0LB_1RA1RC_1LF1RC_0RC0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RE_0LD0RB_1LA1LC_1RF1LC_0LC0RE_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_116_02 : ~halts (TM_from_str "1RB0RG_1LC1LF_0LE0LD_1LB0RD_1RA0LE_---1LA_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RF_0RE0RD_1RB0LD_1LA0RE_---1RA_1LE1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_116_03 : ~halts (TM_from_str "1RB0RG_1LC1LF_0RD0LC_1LB0RE_1RF1RE_1RA1LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RF_0LD0RC_1RB0LE_1LF1LE_1LA1RF_---1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_116_04 : ~halts (TM_from_str "1RB0RG_1LC1LF_0RE0LD_0LC0LB_0RA1RE_0RA1RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RF_0LE0RD_0RC0RB_0LA1LE_0LA1LD_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_116_05 : ~halts (TM_from_str "1RB0RG_1LC1LF_1LD1LC_0LE0LC_1RF---_0RG0RF_0LG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RF_1RD1RC_0RE0RC_1LF---_0LG0LF_0RG1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_116_06 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LD0LD_1RE0LA_1RF1RD_---0RB_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RD0RD_1LE0RA_1LF1LD_---0LB_0RC0LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_116_07 : ~halts (TM_from_str "1RB0RG_1LC1RB_0RE0LD_1LC1LD_1LF1RE_---1LA_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LB_0LE0RD_1RC1RD_1RF1LE_---1RA_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_116_08 : ~halts (TM_from_str "1RB0RG_1LC1RC_0RE0LD_1LB0LA_1LB1RF_0RC1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LC_0LE0RD_1RB0RA_1RB1LF_0LC1LD_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_116_09 : ~halts (TM_from_str "1RB0RG_1LC1RD_1LE0RB_1RC0RF_1LD1LF_1RA0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LD_1RE0LB_1LC0LF_1RD1RF_1LA0RC_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_116_10 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD0LC_1LE0LF_0RB0RA_1LC1RC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD0RC_1RE0RF_0LB0LA_1RC1LC_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_116_11 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LD0LC_0RE0LB_1RF1RA_0RA0RE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_0RD0RC_0LE0RB_1LF1LA_0LA0LE_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_116_12 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LD0LC_1RE1LB_1LF---_1RE0RA_1RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_0RD0RC_1LE1RB_1RF---_1LE0LA_1LC1LG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_116_13 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LE0LD_1LC0LB_0RA0LF_0RB0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_0RE0RD_1RC0RB_0LA0RF_0LB0LA_0LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_116_14 : ~halts (TM_from_str "1RB0RG_1LC1RF_0LE0LD_1LC0LD_0RA0LF_0RB0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_0RE0RD_1RC0RD_0LA0RF_0LB0LA_0LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_116_15 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD0LC_1LE1LC_0RB1LA_0RE0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD0RC_1RE1RC_0LB1RA_0LE0RE_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_116_16 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD1RD_0LE0LC_1RA0RB_1LA1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD1LD_0RE0RC_1LA0LB_1RA1LE_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_116_17 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RD0LC_1LE1RF_0RF0LE_1RA---_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LD0RC_1RE1LF_0LF0RE_1LA---_1LC1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_116_18 : ~halts (TM_from_str "1RB0RG_1RC---_0LD0RD_0RF0LE_1LC1LE_1RA1RD_1RF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_0RD0LD_0LF0RE_1RC1RE_1LA1LD_1LF1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_116_19 : ~halts (TM_from_str "1RB0RG_1RC---_0LD1LG_1RF0LE_1LD1LC_1RA0RG_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_0RD1RG_1LF0RE_1RD1RC_1LA0LG_1LD0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_116_20 : ~halts (TM_from_str "1RB0RG_1RC---_1RD1LC_1RE0RA_1RF0LE_0LC0RF_1LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC---_1LD1RC_1LE0LA_1LF0RE_0RC0LF_1RG1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_116_21 : ~halts (TM_from_str "1RB0RG_1RC0LA_0RD1LA_1RE0RB_0RF---_1LG1RG_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RA_0LD1RA_1LE0LB_0LF---_1RG1LG_1RC0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_116_22 : ~halts (TM_from_str "1RB0RG_1RC0LB_0LD0LG_1LE1LD_0RF1RB_0RA1RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_0RD0RG_1RE1RD_0LF1LB_0LA1LF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_116_23 : ~halts (TM_from_str "1RB0RG_1RC0LB_0LD0RF_1LE1LD_0RF1RB_---1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_0RD0LF_1RE1RD_0LF1LB_---1LG_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_116_24 : ~halts (TM_from_str "1RB0RG_1RC0LB_0LD0RF_1LE1LD_0RF1RB_0RA1RF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RB_0RD0LF_1RE1RD_0LF1LB_0LA1LF_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
