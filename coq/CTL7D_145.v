(* CTL7D_145.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 145) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_145_00 : ~halts (TM_from_str "1RB1LF_1RC0LB_1LD1LD_0RE0LD_1RF---_1RG0RA_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RB_1RD1RD_0LE0RD_1LF---_1LG0LA_1RB1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_145_01 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD1RB_1LE0RB_1LA1LB_1LG1LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD1LB_1RE0LB_1RA1RB_1RG1RD_0RE---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_145_02 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD1RB_1LE0RB_1LA1LB_1LG1LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD1LB_1RE0LB_1RA1RB_1RG1RD_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_145_03 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD1RB_1LE0RB_1LA1LB_1LG1LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD1LB_1RE0LB_1RA1RB_1RG1RD_1RC---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_145_04 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD0RB_1LE1RA_0LA0LG_0LD1LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_0LD0LB_1RE1LA_0RA0RG_0RD1RD_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_145_05 : ~halts (TM_from_str "1RB1LF_1RC0LF_0RD0RE_1LB0RF_1RD1LG_1LA0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_0LD0LE_1RB0LF_1LD1RG_1RA0LB_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_145_06 : ~halts (TM_from_str "1RB1LF_1RC0LG_0LD0RB_---1RE_1LA0LC_1LE1LG_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_0RD0LB_---1LE_1RA0RC_1RE1RG_1RB1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_145_07 : ~halts (TM_from_str "1RB1LF_1RC0LG_1RD0LA_1RE0RC_0LE1LA_0LB1LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RG_1LD0RA_1LE0LC_0RE1RA_0RB1RC_---1RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_145_08 : ~halts (TM_from_str "1RB1LF_1RC0RA_0LD1LG_0LE1RE_1LA1LC_1RB0RE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_0RD1RG_0RE1LE_1RA1RC_1LB0LE_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_145_09 : ~halts (TM_from_str "1RB1LF_1RC0RA_0RD0RA_1RE0LF_1RF---_0LG0LC_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_0LD0LA_1LE0RF_1LF---_0RG0RC_1RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_145_10 : ~halts (TM_from_str "1RB1LF_1RC0RA_1RD0LG_1RE---_1LA1LE_0LC1RF_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LA_1LD0RG_1LE---_1RA1RE_0RC1LF_0LE1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_145_11 : ~halts (TM_from_str "1RB1LF_1RC0RD_1RD1LG_1LE1RG_0LG0LA_---0LC_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_1LD1RG_1RE1LG_0RG0RA_---0RC_1LB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_145_12 : ~halts (TM_from_str "1RB1LF_1RC0RD_1RD1LG_1LE1RG_1LE0LA_---0LC_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LD_1LD1RG_1RE1LG_1RE0RA_---0RC_1LB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_145_13 : ~halts (TM_from_str "1RB1LF_1RC0RE_0LD1RG_1LA1LD_1RB0RF_1RD0LD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_0RD1LG_1RA1RD_1LB0LF_1LD0RD_---1LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_145_14 : ~halts (TM_from_str "1RB1LF_1RC0RG_0LD0LF_0RE1LD_1RA1LC_0LE0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_0RD0RF_0LE1RD_1LA1RC_0RE0RA_0LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_145_15 : ~halts (TM_from_str "1RB1LF_1RC0RG_0LD0LF_1RB1LE_1RA1LC_0LE0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_0RD0RF_1LB1RE_1LA1RC_0RE0RA_0LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_145_16 : ~halts (TM_from_str "1RB1LF_1RC0RG_0LD0LF_1RB1LE_1RD1LC_0LE0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_0RD0RF_1LB1RE_1LD1RC_0RE0RA_0LA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_145_17 : ~halts (TM_from_str "1RB1LF_1RC0RG_1RD0LA_1LE0RC_1LA0LF_0LB1LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_1LD0RA_1RE0LC_1RA0RF_0RB1RC_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_145_18 : ~halts (TM_from_str "1RB1LF_1RC1LA_1RD---_0RE1RF_1LF0LB_0LG0RG_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RA_1LD---_0LE1LF_1RF0RB_0RG0LG_0LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_145_19 : ~halts (TM_from_str "1RB1LF_1RC1LA_1RD0LD_0LE0LA_---0LB_1RG1LC_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RA_1LD0RD_0RE0RA_---0RB_1LG1RC_0LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_145_20 : ~halts (TM_from_str "1RB1LF_1RC1LB_0RD0LE_1LD1RC_---0LA_1RG0LF_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RB_0LD0RE_1RD1LC_---0RA_1LG0RF_0LC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_145_21 : ~halts (TM_from_str "1RB1LF_1RC1LD_1RD0LA_1LE0RC_---1LF_0LB0LG_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RD_1LD0RA_1RE0LC_---1RF_0RB0RG_0LC1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_145_22 : ~halts (TM_from_str "1RB1LF_1RC1LE_1RD0LA_1LE0RC_1LG0LF_0LB1LC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_1LD0RA_1RE0LC_1RG0RF_0RB1RC_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_145_23 : ~halts (TM_from_str "1RB1LF_1RC1RA_1RD0RA_1RE0LF_1LA---_0RB0LG_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LA_1LD0LA_1LE0RF_1RA---_0LB0RG_0RF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_145_24 : ~halts (TM_from_str "1RB1LF_1RC1RG_1LD1LA_1RE1LD_---1RA_0LC0RA_1RF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LG_1RD1RA_1LE1RD_---1LA_0RC0LA_1LF0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
