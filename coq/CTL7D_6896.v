(* CTL7D_6896.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6896) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6896_00 : ~halts (TM_from_str "1RB0LC_1LB1LC_1RA1RD_0LE0RF_0LG1RC_---0RG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1RC_1LA1LD_0RE0LF_0RG1LC_---0LG_0LB0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6896_01 : ~halts (TM_from_str "1RB0LC_1LB1LC_1RA1RD_0LE0RF_1LB1RC_---0RG_0RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1RC_1LA1LD_0RE0LF_1RB1LC_---0LG_0LB0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6896_02 : ~halts (TM_from_str "1RB0LC_1LB1LC_1RD1RE_0LG0LC_1RA0RF_---0RG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1RC_1LD1LE_0RG0RC_1LA0LF_---0LG_0LB0RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6896_03 : ~halts (TM_from_str "1RB0LC_1LB1RC_0RD1LA_1LE1RF_1LC1RE_1LF1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1LC_0LD1RA_1RE1LF_1RC1LE_1RF1LG_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6896_04 : ~halts (TM_from_str "1RB0LC_1LB1RC_0RD1LA_1LE1RF_1LC1RE_1RD1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1LC_0LD1RA_1RE1LF_1RC1LE_1LD1LG_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6896_05 : ~halts (TM_from_str "1RB0LC_1LC0LA_0RG1LD_1LE0LD_1RF---_0RF1RG_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RA_0LG1RD_1RE0RD_1LF---_0LF1LG_1RA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6896_06 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LD0LB_0RE0LG_1LA1RF_1RA0RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1RD0RB_0LE0RG_1RA1LF_1LA0LD_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6896_07 : ~halts (TM_from_str "1RB0LC_1LC1LD_0LG1LA_1RE1LD_1LD1RF_1RA0RE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RD_0RG1RA_1LE1RD_1RD1LF_1LA0LE_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6896_08 : ~halts (TM_from_str "1RB0LC_1LC1LG_1LF0LD_1RE---_0RE0RB_1RB0LF_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RG_1RF0RD_1LE---_0LE0LB_1LB0RF_1LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6896_09 : ~halts (TM_from_str "1RB0LC_1LC1RA_1LD0LC_0LE0RF_1RF---_0RG0LB_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LA_1RD0RC_0RE0LF_1LF---_0LG0RB_1LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6896_10 : ~halts (TM_from_str "1RB0LC_1RC---_0LD1LE_0RA1LD_0RF1RE_1LE1RG_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_0RD1RE_0LA1RD_0LF1LE_1RE1LG_1LD1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6896_11 : ~halts (TM_from_str "1RB0LC_1RC---_0LD1RE_0RA1LD_0RF1RE_1RG1RG_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_0RD1LE_0LA1RD_0LF1LE_1LG1LG_1LD1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6896_12 : ~halts (TM_from_str "1RB0LC_1RC0RE_0RD1LF_1LA1RD_1LB0LC_1LG0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_0LD1RF_1RA1LD_1RB0RC_1RG0RB_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6896_13 : ~halts (TM_from_str "1RB0LC_1RC0RE_0RD1LF_1LA1RD_1LB0LC_1LG0LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_0LD1RF_1RA1LD_1RB0RC_1RG0RB_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6896_14 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD1RE_0LG0LC_0RF---_1RA0RC_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD1LE_0RG0RC_0LF---_1LA0LC_0RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6896_15 : ~halts (TM_from_str "1RB0LC_1RC0RF_1RD0LE_0LE1RF_1LA1LD_0RC1RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1LD0RE_0RE1LF_1RA1RD_0LC1LG_1RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6896_16 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LD0LE_1LA1LD_---0RF_0RG1LA_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RD0RE_1RA1RD_---0LF_0LG1RA_0RA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6896_17 : ~halts (TM_from_str "1RB0LC_1RC1RF_1LD0RB_0RD1LE_0LA1RE_1LA0RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LF_1RD0LB_0LD1RE_0RA1LE_1RA0LG_---0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6896_18 : ~halts (TM_from_str "1RB0LC_1RC1RG_1LD1RA_0LF0RE_---1LC_0RA0LG_0LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LG_1RD1LA_0RF0LE_---1RC_0LA0RG_0RE0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6896_19 : ~halts (TM_from_str "1RB0LD_0LC1RE_1LA1LD_0RE0LG_1LF0RF_1LC0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC1LE_1RA1RD_0LE0RG_1RF0LF_1RC0LE_1RE---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6896_20 : ~halts (TM_from_str "1RB0LD_0RC0RA_1LD1LF_0LE0LG_1RA0RB_0LC1LB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LA_1RD1RF_0RE0RG_1LA0LB_0RC1RB_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6896_21 : ~halts (TM_from_str "1RB0LD_0RC0RB_1LD1RC_1RC0LE_1RF1LE_---1RG_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LB_1RD1LC_1LC0RE_1LF1RE_---1LG_0LA1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6896_22 : ~halts (TM_from_str "1RB0LD_0RC0RD_1LA0LC_0RE0LF_1LF1RG_0LC---_0LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0LD_1RA0RC_0LE0RF_1RF1LG_0RC---_0RG0LB") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6896_23 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LD0LD_0LE0LD_0RF1LD_1RG---_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LF_1RD0RD_0RE0RD_0LF1RD_1LG---_0LA0LG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6896_24 : ~halts (TM_from_str "1RB0LD_1LB1LC_1RA1RE_0LB1RC_---0RF_0RD0RG_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RB1RC_1LA1LE_0RB1LC_---0LF_0LD0LG_0LB0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
