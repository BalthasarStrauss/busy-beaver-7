(* CTL7D_2896.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2896) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2896_00 : ~halts (TM_from_str "1RB0RC_1LA1RF_1LD0LC_1LE0LA_1LA1LA_1LG0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA1LF_1RD0RC_1RE0RA_1RA1RA_1RG0LG_---1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2896_01 : ~halts (TM_from_str "1RB0RC_1LC0LB_1RF0LD_1LE1LE_0RB1RG_---1RE_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RB_1LF0RD_1RE1RE_0LB1LG_---1LE_1LA1RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2896_02 : ~halts (TM_from_str "1RB0RC_1LC0LC_1LD1LB_0RE0LG_0RB1RF_1RE1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RC_1RD1RB_0LE0RG_0LB1LF_1LE1LA_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2896_03 : ~halts (TM_from_str "1RB0RC_1LC0RE_1LD0LB_1LE0LF_1RB0RA_1LG---_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LE_1RD0RB_1RE0RF_1LB0LA_1RG---_1RC1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2896_04 : ~halts (TM_from_str "1RB0RC_1LC0RG_1RF0RD_1RC0LE_1LD0LE_1LE0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LG_1LF0LD_1LC0RE_1RD0RE_1RE0LA_1RD---") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2896_05 : ~halts (TM_from_str "1RB0RC_1LC1RA_1RD1LD_0RB0LE_0RG1LF_0LA0LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LA_1LD1RD_0LB0RE_0LG1RF_0RA0RG_1LB---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2896_06 : ~halts (TM_from_str "1RB0RC_1LC1RE_1LG0LD_1RA1LF_0LF---_0LC0RD_1RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC1LE_1RG0RD_1LA1RF_0RF---_0RC0LD_1LG0RF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2896_07 : ~halts (TM_from_str "1RB0RC_1RC---_0LD0RF_0LE1LD_0RB1RG_1RA0RG_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_0RD0LF_0RE1RD_0LB1LG_1LA0LG_1RG0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2896_08 : ~halts (TM_from_str "1RB0RC_1RC---_1LD0RF_1LF0LE_1RB1RD_0LA0RG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1RD0LF_1RF0RE_1LB1LD_0RA0LG_1LA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2896_09 : ~halts (TM_from_str "1RB0RC_1RC---_1RD0LE_1LC1RG_1LC0LF_0LC1LE_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC---_1LD0RE_1RC1LG_1RC0RF_0RC1RE_1LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2896_10 : ~halts (TM_from_str "1RB0RC_1RC1RA_1LD1LE_0LE0LD_0RF0LC_1RG---_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LA_1RD1RE_0RE0RD_0LF0RC_1LG---_0LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2896_11 : ~halts (TM_from_str "1RB0RC_1RC1RE_1LD0LE_0RB1LD_0RA0LF_1LC1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LE_1RD0RE_0LB1RD_0LA0RF_1RC1RG_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2896_12 : ~halts (TM_from_str "1RB0RD_0LB0LC_1LD1LG_0LE1LD_1RF0LF_1RC1LA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RB0RC_1RD1RG_0RE1RD_1LF0RF_1LC1RA_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2896_13 : ~halts (TM_from_str "1RB0RD_0LB1LC_0LD1LC_1RE0LE_1RF1LG_1LB0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RB1RC_0RD1RC_1LE0RE_1LF1RG_1RB0RA_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2896_14 : ~halts (TM_from_str "1RB0RD_0LC---_1RF1LD_0RE0LG_1LC0LE_1RA0RC_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC---_1LF1RD_0LE0RG_1RC0RE_1LA0LC_1RD1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2896_15 : ~halts (TM_from_str "1RB0RD_0LC0RE_0RC1LD_0LE0LF_1RA1LB_1LE0LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LE_0LC1RD_0RE0RF_1LA1RB_1RE0RG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2896_16 : ~halts (TM_from_str "1RB0RD_0LC0RE_0RF1LD_1RB0LG_0RB---_1RA1LF_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0LE_0LF1RD_1LB0RG_0LB---_1LA1RF_0RD0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2896_17 : ~halts (TM_from_str "1RB0RD_0RC0RF_1RD0LG_1LE1RC_1RA0LF_0LA0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LF_1LD0RG_1RE1LC_1LA0RF_0RA0RD_---0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2896_18 : ~halts (TM_from_str "1RB0RD_0RC1LD_0RD0LE_1LE1RA_1LF1LB_0LB0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RD_0LD0RE_1RE1LA_1RF1RB_0RB0RG_0LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2896_19 : ~halts (TM_from_str "1RB0RD_0RC1LF_1LD1RC_1LA0LE_0RC1LB_0LG0LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1RF_1RD1LC_1RA0RE_0LC1RB_0RG0RA_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2896_20 : ~halts (TM_from_str "1RB0RD_0RC1RG_0LD0RA_1LE1LE_0LF1LD_1RF0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LG_0RD0LA_1RE1RE_0RF1RD_1LF0RC_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_2896_21 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RA0LB_1RE1RF_1RA0RE_0RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RB_1LA0RB_1LE1LF_1LA0LE_0LG0RF_0LA---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 4 3 24 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2896_22 : ~halts (TM_from_str "1RB0RD_1LC0LD_1RD0LC_0LE1RF_0RG0LB_0LG---_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RD_1LD0RC_0RE1LF_0LG0RB_0RG---_1LA0LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2896_23 : ~halts (TM_from_str "1RB0RD_1LC0RC_1RE0LD_1RA0LG_1RF1LA_1LG---_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LC_1LE0RD_1LA0RG_1LF1RA_1RG---_1RD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2896_24 : ~halts (TM_from_str "1RB0RD_1LC0RE_1LD0LD_1RA0LC_0RF1LD_1RG0RA_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LE_1RD0RD_1LA0RC_0LF1RD_1LG0LA_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
