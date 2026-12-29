(* CTL7D_6863.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6863) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6863_00 : ~halts (TM_from_str "1RB0LA_1LC0LD_0LC0LD_0LE1LA_1RF---_0RF1RG_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_0RC0RD_0RE1RA_1LF---_0LF1LG_1RD0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6863_01 : ~halts (TM_from_str "1RB0LA_1LC0LD_0LF0LD_0RE1LA_1LD0LC_1RG---_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_0RF0RD_0LE1RA_1RD0RC_1LG---_0LG1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6863_02 : ~halts (TM_from_str "1RB0LA_1LC0LD_1LD0LC_0LE1LA_1RE0LF_---0RG_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_1RD0RC_0RE1RA_1LE0RF_---0LG_0LG1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6863_03 : ~halts (TM_from_str "1RB0LA_1LC0LD_1LD0LC_1RD0LE_1LA0LF_1RG---_0RG1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_1RD0RC_1LD0RE_1RA0RF_1LG---_0LG1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6863_04 : ~halts (TM_from_str "1RB0LA_1LC0LD_1RF0LD_0LE1LA_0LC---_0RF1RG_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RD_1LF0RD_0RE1RA_0RC---_0LF1LG_1RD0LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6863_05 : ~halts (TM_from_str "1RB0LA_1LC0LE_---0LD_1LE0LC_1RF1LA_0RF0RG_1LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_---0RD_1RE0RC_1LF1RA_0LF0LG_1RF1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6863_06 : ~halts (TM_from_str "1RB0LA_1LC0LE_---0LD_1LE0LC_1RF1LA_0RG0RF_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_---0RD_1RE0RC_1LF1RA_0LG0LF_0LG1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6863_07 : ~halts (TM_from_str "1RB0LA_1LC0LE_0LE0LD_1RE---_1RF1LA_0LG0RB_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_0RE0RD_1LE---_1LF1RA_0RG0LB_0LE0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6863_08 : ~halts (TM_from_str "1RB0LA_1LC0LE_0LG0RD_1RF1LE_0LD0RC_0RF0RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_0RG0LD_1LF1RE_0RD0LC_0LF0LB_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6863_09 : ~halts (TM_from_str "1RB0LA_1LC0LE_0RE0LD_1RE---_0RF1LA_0LC1RG_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_0LE0RD_1LE---_0LF1RA_0RC1LG_1RE0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6863_10 : ~halts (TM_from_str "1RB0LA_1LC0LE_1LA0LD_1RE0LF_0LD1LA_1RG---_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1RA0RD_1LE0RF_0RD1RA_1LG---_0LG0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6863_11 : ~halts (TM_from_str "1RB0LA_1LC0LE_1RG0LD_1LE---_0RF1LA_1LE0LC_0RG1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RE_1LG0RD_1RE---_0LF1RA_1RE0RC_0LG1LF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6863_12 : ~halts (TM_from_str "1RB0LA_1LC0LF_0LE0LD_1RD0RB_---1LA_0RG1RC_0RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_0RE0RD_1LD0LB_---1RA_0LG1LC_0LG1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6863_13 : ~halts (TM_from_str "1RB0LA_1LC0LF_0LF1LD_0RE---_1LF0LC_1RG1LA_0RG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RF_0RF1RD_0LE---_1RF0RC_1LG1RA_0LG1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6863_14 : ~halts (TM_from_str "1RB0LA_1LC0LG_---1LD_1RE---_1LG1RF_1LF0RE_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_---1RD_1LE---_1RG1LF_1RF0LE_0RG1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6863_15 : ~halts (TM_from_str "1RB0LA_1LC0LG_---1LD_1RE1LB_1LG1RF_1LF0RE_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_---1RD_1LE1RB_1RG1LF_1RF0LE_1LD1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6863_16 : ~halts (TM_from_str "1RB0LA_1LC0LG_0LD0LC_1RE---_0RE1RF_1LG0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_0RD0RC_1LE---_0LE1LF_1RG0RC_---1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6863_17 : ~halts (TM_from_str "1RB0LA_1LC0LG_0LG0LD_1RE---_1RF0RE_0LE0RB_1RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_0RG0RD_1LE---_1LF0LE_0RE0LB_1LF1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6863_18 : ~halts (TM_from_str "1RB0LA_1LC0LG_0RB0LD_1RE---_0RE1RF_1LB0LC_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_0LB0RD_1LE---_0LE1LF_1RB0RC_1RA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6863_19 : ~halts (TM_from_str "1RB0LA_1LC0LG_0RB0LD_1RE---_0RE1RF_1LF0LC_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_0LB0RD_1LE---_0LE1LF_1RF0RC_1RA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6863_20 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LA1LD_1RE---_0LC0RF_0RF0RB_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RA1RD_1LE---_0RC0LF_0LF0LB_1LE0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6863_21 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LB1LD_1RE---_0LG1RF_1LF0RE_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RB1RD_1LE---_0RG1LF_1RF0LE_1LC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6863_22 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LD0LD_1RE0RG_1RF---_0LC0RB_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RD0RD_1LE0LG_1LF---_0RC0LB_0LE1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6863_23 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LE0LD_1RE---_1RF0RG_1LF0RB_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RE0RD_1LE---_1LF0LG_1RF0LB_0LE1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6863_24 : ~halts (TM_from_str "1RB0LA_1LC0LG_1LG0LD_0LE0LG_1RF---_0RF1RC_0LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RG_1RG0RD_0RE0RG_1LF---_0LF1LC_0RE1RA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
