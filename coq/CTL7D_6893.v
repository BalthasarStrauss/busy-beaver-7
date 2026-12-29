(* CTL7D_6893.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6893) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6893_00 : ~halts (TM_from_str "1RB0LA_1LB0LC_0LD1LA_1RE---_0RE1RF_1LG0LB_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_0RD1RA_1LE---_0LE1LF_1RG0RB_1RD1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6893_01 : ~halts (TM_from_str "1RB0LA_1LB0LC_0LD1LA_1RE---_0RE1RF_1LG0LB_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_0RD1RA_1LE---_0LE1LF_1RG0RB_1LB0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6893_02 : ~halts (TM_from_str "1RB0LA_1LB0LC_0LD1LG_1RE---_0RE1RF_1LC0LB_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_0RD1RG_1LE---_0LE1LF_1RC0RB_1LB0RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6893_03 : ~halts (TM_from_str "1RB0LA_1LB0LC_0LD1RD_0LE---_1RF1LA_0RF1RG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_0RD1LD_0RE---_1LF1RA_0LF1LG_1RE0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6893_04 : ~halts (TM_from_str "1RB0LA_1LB0LC_1LD1LA_1RE---_0RF0RE_0RF1RG_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0RC_1RD1RA_1LE---_0LF0LE_0LF1LG_1RC0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RNGS_mod_QSym_FAR mir=True *)
Lemma ctld_6893_05 : ~halts (TM_from_str "1RB0LA_1LB0RC_1RF0RD_1LE1RE_0LF---_1LA1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RB0LC_1LF0LD_1RE1LE_0RF---_1RA1LG_1LC---") (RNGS_mod_QSym_FAR 20000 10000 0 0 0 1 3 3 12 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6893_06 : ~halts (TM_from_str "1RB0LA_1LC0LC_1RE1LD_0RB---_0RE0RF_1LG1LA_0LG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RC_1LE1RD_0LB---_0LE0LF_1RG1RA_0RG1LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6893_07 : ~halts (TM_from_str "1RB0LA_1LC0LD_1RC0LB_1RE0LG_0RE1RF_1LD0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_1LC0RB_1LE0RG_0LE1LF_1RD0RC_1RA---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6893_08 : ~halts (TM_from_str "1RB0LA_1LC0LD_1RF0LD_0LE1LA_0LC---_0RF1RG_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_1LF0RD_0RE1RA_0RC---_0LF1LG_1RD0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6893_09 : ~halts (TM_from_str "1RB0LA_1LC0LE_---0LD_0LE---_1RF1LA_0RF1RG_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_---0RD_0RE---_1LF1RA_0LF1LG_1RE0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6893_10 : ~halts (TM_from_str "1RB0LA_1LC0LE_---0LD_1LE0LC_0RF1LA_1RG0LF_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_---0RD_1RE0RC_0LF1RA_1LG0RF_0LG1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6893_11 : ~halts (TM_from_str "1RB0LA_1LC0LE_---0LD_1RE---_1RF1LA_0LG0RG_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_---0RD_1LE---_1LF1RA_0RG0LG_1RG0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6893_12 : ~halts (TM_from_str "1RB0LA_1LC0LE_---1RD_1RF1LB_0LD1LA_0RF1RG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_---1LD_1LF1RB_0RD1RA_0LF1LG_1RE0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6893_13 : ~halts (TM_from_str "1RB0LA_1LC0LE_0LC1RD_1LA1LE_0RD0LF_1RG---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_0RC1LD_1RA1RE_0LD0RF_1LG---_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6893_14 : ~halts (TM_from_str "1RB0LA_1LC0LE_0LD0LC_0LE---_1RF1LA_0RF1RG_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_0RD0RC_0RE---_1LF1RA_0LF1LG_1RE0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6893_15 : ~halts (TM_from_str "1RB0LA_1LC0LE_0RA1RD_0RD1RE_1LB0LF_0LG1LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_0LA1LD_0LD1LE_1RB0RF_0RG1RA_1LD---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6893_16 : ~halts (TM_from_str "1RB0LA_1LC0LE_0RD0LB_1LE0LC_1RF1LA_---0RG_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_0LD0RB_1RE0RC_1LF1RA_---0LG_0LG1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6893_17 : ~halts (TM_from_str "1RB0LA_1LC0LE_1LA1RD_0LC1LE_0LF0RD_1RG---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1RA1LD_0RC1RE_0RF0LD_1LG---_0LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6893_18 : ~halts (TM_from_str "1RB0LA_1LC0LE_1RD0LD_0LE---_1RF1LA_0RF1RG_1LG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1LD0RD_0RE---_1LF1RA_0LF1LG_1RG0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6893_19 : ~halts (TM_from_str "1RB0LA_1LC0LE_1RF0LD_1LE0LC_1RC1LA_0RG---_0RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1LF0RD_1RE0RC_1LC1RA_0LG---_0LF1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6893_20 : ~halts (TM_from_str "1RB0LA_1LC0LF_0LF0LD_1RD0RE_1LC1RG_---1LA_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_0RF0RD_1LD0LE_1RC1LG_---1RA_1RD0LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6893_21 : ~halts (TM_from_str "1RB0LA_1LC0LF_0RE1LD_1RE---_1RG0RB_0RE1LA_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_0LE1RD_1LE---_1LG0LB_0LE1RA_1RF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6893_22 : ~halts (TM_from_str "1RB0LA_1LC0LF_1LE0LD_1RD0RB_---0RF_1RG1LA_0LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_1RE0RD_1LD0LB_---0LF_1LG1RA_0RE0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6893_23 : ~halts (TM_from_str "1RB0LA_1LC0LG_0LD0LC_1RE---_0RE1RF_1LG0RF_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_0RD0RC_1LE---_0LE1LF_1RG0LF_1LC1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6893_24 : ~halts (TM_from_str "1RB0LA_1LC0LG_0LG0LD_1RE0RG_1RF---_0LC0RB_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_0RG0RD_1LE0LG_1LF---_0RC0LB_0LE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
