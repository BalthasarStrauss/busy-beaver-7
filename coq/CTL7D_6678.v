(* CTL7D_6678.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6678) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6678_00 : ~halts (TM_from_str "1RB0RC_0LC1LD_1RF0LD_1LE1RE_0LB0LA_0RG---_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RD_1LF0RD_1RE1LE_0RB0RA_0LG---_1LD0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6678_01 : ~halts (TM_from_str "1RB0RC_1LA0LD_1RF0LD_1LE0LA_1RD0LD_1RG---_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RD_1LF0RD_1RE0RA_1LD0RD_1LG---_1LB0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6678_02 : ~halts (TM_from_str "1RB0RC_1LA0LF_1RF0LD_1LE---_0LB0RE_1LB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RA0RF_1LF0RD_1RE---_0RB0LE_1RB1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6678_03 : ~halts (TM_from_str "1RB0RC_1LC0LE_1RF0RD_1RE0LE_1LD0LA_1RG---_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0RE_1LF0LD_1LE0RE_1RD0RA_1LG---_1LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6678_04 : ~halts (TM_from_str "1RB0RE_0LC0LE_1RD1RC_0RE1RG_1LF0LA_0LG---_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RE_1LD1LC_0LE1LG_1RF0RA_0RG---_0LC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6678_05 : ~halts (TM_from_str "1RB0RE_0LC0LF_1LE1LD_0LB1RG_1RF---_1LB1RG_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RF_1RE1RD_0RB1LG_1LF---_1RB1LG_0LA0RD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6678_06 : ~halts (TM_from_str "1RB0RE_0LC0LF_1RE1LD_0LB1RD_1RF0RB_1LB1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RF_1LE1RD_0RB1LD_1LF0LB_1RB1LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6678_07 : ~halts (TM_from_str "1RB0RE_0LC0RF_---1LD_1RA0LD_1RF1RE_1RA1LG_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_---1RD_1LA0RD_1LF1LE_1LA1RG_1RB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6678_08 : ~halts (TM_from_str "1RB0RE_0LC1RF_1LA1LD_0LE1LC_1LA1LB_1RG0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC1LF_1RA1RD_0RE1RC_1RA1RB_1LG0LB_---1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6678_09 : ~halts (TM_from_str "1RB0RE_1LC1RD_0LE1RD_0RF1LE_1LA0LB_1RE0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LD_0RE1LD_0LF1RE_1RA0RB_1LE0LG_1LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6678_10 : ~halts (TM_from_str "1RB0RE_1RC0LD_1LD---_1RF0LE_0RG0LF_0RC0RG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RD_1RD---_1LF0RE_0LG0RF_0LC0LG_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6678_11 : ~halts (TM_from_str "1RB0RF_0LC0LE_0RB0RD_0LE1RG_1LF1LC_1RE0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RE_0LB0LD_0RE1LG_1RF1RC_1LE0RE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6678_12 : ~halts (TM_from_str "1RB0RF_0LC1RE_0RA1LD_0LC1LD_1LF1RE_1RG1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LE_0LA1RD_0RC1RD_1RF1LE_1LG1LA_0LD---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6678_13 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD0LA_0LE1RA_0LB1LE_1RG0RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RE_1LD0RA_0RE1LA_0RB1RE_1LG0LB_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6678_14 : ~halts (TM_from_str "1RB0RF_1RC0LC_1RD0RD_1LE1RA_1LB0LB_1RG1RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RC_1LD0LD_1RE1LA_1RB0RB_1LG1LB_---0RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6678_15 : ~halts (TM_from_str "1RB0RF_1RC0LD_0LD0LB_1RE1LB_1RA---_1RG0RE_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_0RD0RB_1LE1RB_1LA---_1LG0LE_1RA0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6678_16 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD0LF_0LE1RA_0LB1LE_1RB---_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1LD0RF_0RE1LA_0RB1RE_1LB---_1LF0LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6678_17 : ~halts (TM_from_str "1RB0RG_0RC1RE_1LD---_1LE1RA_1LG0RF_0LB0LF_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LE_1RD---_1RE1LA_1RG0LF_0RB0RF_1LD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6678_18 : ~halts (TM_from_str "1RB0RG_1LC0LE_0RA0RD_---0LE_1LF1RC_0LB0LE_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_0LA0LD_---0RE_1RF1LC_0RB0RE_1LE0RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6678_19 : ~halts (TM_from_str "1RB0RG_1LC0LE_1RE0RD_0LB0LE_1LD1RF_0RA1LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_1LE0LD_0RB0RE_1RD1LF_0LA1RD_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6678_20 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RE0LD_1LA1RG_1LF0RB_0LB---_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_1LE0RD_1RA1LG_1RF0LB_0RB---_0RC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6678_21 : ~halts (TM_from_str "1RB0RG_1LC1RA_1LE0LD_1RE0LF_1RB---_0RG1LA_0RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1RE0RD_1LE0RF_1LB---_0LG1RA_0LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6678_22 : ~halts (TM_from_str "1RB0RG_1RC1RA_0LD1RF_0RF1LE_1LD0LD_0RB1RC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_0RD1LF_0LF1RE_1RD0RD_0LB1LC_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6678_23 : ~halts (TM_from_str "1RB1LA_1LC1RE_1LC1LD_1LA1LF_0RG1RC_1RD0LD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_1RC1RD_1RA1RF_0LG1LC_1LD0RD_---0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6678_24 : ~halts (TM_from_str "1RB1LB_0LC0LE_---1RD_0LE0LA_1LG0RF_1LD0RE_1RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0RC0RE_---1LD_0RE0RA_1RG0LF_1RD0LE_1LF0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
