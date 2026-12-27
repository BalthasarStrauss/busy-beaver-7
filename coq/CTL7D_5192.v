(* CTL7D_5192.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5192) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5192_00 : ~halts (TM_from_str "1RB1RF_1LC1RE_0LE0LD_1LC0LC_0RA0LA_0RG---_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1LE_0RE0RD_1RC0RC_0LA0RA_0LG---_1LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5192_01 : ~halts (TM_from_str "1RB1RF_1RC0LB_1LD1RG_1LE1LD_1RA0LF_1RA0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_1RD1LG_1RE1RD_1LA0RF_1LA0LA_---0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5192_02 : ~halts (TM_from_str "1RB1RF_1RC0RC_1RD1RG_1LE1LF_0LF0LD_1RA0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LC_1LD1LG_1RE1RF_0RF0RD_1LA0LE_0RF---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5192_03 : ~halts (TM_from_str "1RB1RF_1RC1LC_1LD1LB_0LE0LC_1RE0RA_0RG1RE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RC_1RD1RB_0RE0RC_1LE0LA_0LG1LE_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5192_04 : ~halts (TM_from_str "1RB1RF_1RC1LE_0RD0LC_1RE1LF_0LB1LB_1RA0RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_0LD0RC_1LE1RF_0RB1RB_1LA0LG_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5192_05 : ~halts (TM_from_str "1RB1RF_1RC1LG_1LD0RB_1LE0LD_0RA0LC_0RD1RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RG_1RD0LB_1RE0RD_0LA0RC_0LD1LA_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5192_06 : ~halts (TM_from_str "1RB1RG_0LC0LB_1LD0RD_0RE0LF_1RC1RA_1LC0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RB_1RD0LD_0LE0RF_1LC1LA_1RC0RF_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5192_07 : ~halts (TM_from_str "1RB1RG_0LC0RE_0RA1LD_1LE0LB_1RF0LA_1RC1RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LE_0LA1RD_1RE0RB_1LF0RA_1LC1LD_1RC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5192_08 : ~halts (TM_from_str "1RB1RG_0LC0RF_1LD1LB_1LE0LC_0RB0LE_1RG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LF_1RD1RB_1RE0RC_0LB0RE_1LG0RD_1LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5192_09 : ~halts (TM_from_str "1RB1RG_0RC1RD_1RD0LC_1LE0RC_1LF0LE_0RA0LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LD_1LD0RC_1RE0LC_1RF0RE_0LA0RA_1LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5192_10 : ~halts (TM_from_str "1RB1RG_1LB1LC_1LD1LC_1LE0LC_1RF0RA_0RA0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB1RC_1RD1RC_1RE0RC_1LF0LA_0LA0RG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5192_11 : ~halts (TM_from_str "1RB1RG_1LB1LC_1LD1LC_1LE0LC_1RF0RA_1LG0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB1RC_1RD1RC_1RE0RC_1LF0LA_1RG0RG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5192_12 : ~halts (TM_from_str "1RB1RG_1LB1RC_1RF1LD_1LE1LD_1LC0LC_0RA0LB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB1LC_1LF1RD_1RE1RD_1RC0RC_0LA0RB_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5192_13 : ~halts (TM_from_str "1RB1RG_1LC0LA_1LF1LD_0RE---_0RA0LC_1LE0RC_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_1RF1RD_0LE---_0LA0RC_1RE0LC_0LC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5192_14 : ~halts (TM_from_str "1RB1RG_1LC0LA_1LF1LD_0RE---_0RA0LC_1LE0RE_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RA_1RF1RD_0LE---_0LA0RC_1RE0LE_0LC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5192_15 : ~halts (TM_from_str "1RB1RG_1LC0LE_1LD1LC_1LE0LC_1RF0LF_0RA0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1RD1RC_1RE0RC_1LF0RF_0LA0RG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_5192_16 : ~halts (TM_from_str "1RB1RG_1LC0RE_0LE0LD_0LC1LD_1RF1RE_1RA1LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_0RE0RD_0RC1RD_1LF1LE_1LA1RB_---1LF") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5192_17 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD0LC_0LE0LD_1RF0LF_1RA1LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD0RC_0RE0RD_1LF0RF_1LA1RD_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5192_18 : ~halts (TM_from_str "1RB1RG_1LC0RF_1RD1LB_0RA1RE_1RD0RD_0LC0LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1LD1RB_0LA1LE_1LD0LD_0RC0RF_---1LD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5192_19 : ~halts (TM_from_str "1RB1RG_1LC1RC_1LD1LC_1LE0LC_1RF0RA_1LG0LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LC_1RD1RC_1RE0RC_1LF0LA_1RG0RG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5192_20 : ~halts (TM_from_str "1RB1RG_1RC0LD_1RD1LF_1LE0RC_1LB0LE_---0RA_0RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RD_1LD1RF_1RE0LC_1RB0RE_---0LA_0LE1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5192_21 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD0RF_1LE1LB_0LB1RC_---1RA_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD0LF_1RE1RB_0RB1LC_---1LA_1RA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5192_22 : ~halts (TM_from_str "1RB1RG_1RC0LF_1LD1RF_0LE0LD_1RE1LC_0RA0RC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RF_1RD1LF_0RE0RD_1LE1RC_0LA0LC_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5192_23 : ~halts (TM_from_str "1RB1RG_1RC1LF_1LD0RB_1LE0LD_1RB0LC_---0RA_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1RF_1RD0LB_1RE0RD_1LB0RC_---0LA_0LD1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5192_24 : ~halts (TM_from_str "1RB1RG_1RC1RE_1LD1LD_1RF0RB_0RD1RA_0LA0LF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC1LE_1RD1RD_1LF0LB_0LD1LA_0RA0RF_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
