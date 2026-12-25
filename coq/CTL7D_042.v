(* CTL7D_042.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 42) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_042_00 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LD1LC_1LE0RA_1RF1RA_0RG0RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RD1RC_1RE0LA_1LF1LA_0LG0LE_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_042_01 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LF1LD_1LA1LC_1RG1RA_0RE1RF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1RF1RD_1RA1RC_1LG1LA_0LE1LF_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_042_02 : ~halts (TM_from_str "1RB0LC_1LC0RG_1RD0LB_0RE0LD_0RF1RB_1RA---_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_1LD0RB_0LE0RD_0LF1LB_1LA---_0RC1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_042_03 : ~halts (TM_from_str "1RB0LC_1LC0RG_1RE1LD_0LC1LF_0RA---_0RC0LA_1LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_1LE1RD_0RC1RF_0LA---_0LC0RA_1RE1LF") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_042_04 : ~halts (TM_from_str "1RB0LC_1LC0RG_1RF1LD_1LE1LB_0LB---_1RA0LA_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_1LF1RD_1RE1RB_0RB---_1LA0RA_1LC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_042_05 : ~halts (TM_from_str "1RB0LC_1LC1LB_1LE0RD_0RG1RC_0LA0LF_1LE---_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RB_1RE0LD_0LG1LC_0RA0RF_1RE---_1RA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_042_06 : ~halts (TM_from_str "1RB0LC_1LC1LE_1LA0RD_0RF1RC_1LC0LA_1LG1RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RE_1RA0LD_0LF1LC_1RC0RA_1RG1LG_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_042_07 : ~halts (TM_from_str "1RB0LC_1LC1LE_1LA0RD_1RF1RC_---0LA_0LF0RG_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RE_1RA0LD_1LF1LC_---0RA_0RF0LG_1RG0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_042_08 : ~halts (TM_from_str "1RB0LC_1LC1RA_0LG1LD_1LA1LE_1LF1RE_0RE0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LA_0RG1RD_1RA1RE_1RF1LE_0LE0LB_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_042_09 : ~halts (TM_from_str "1RB0LC_1LC1RC_0RF0LD_1LE0RC_1LA1RE_1LD1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LC_0LF0RD_1RE0LC_1RA1LE_1RD1LG_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_042_10 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LD0LD_1LA1RD_1RF0RG_0RB1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1RD0RD_1RA1LD_1LF0LG_0LB1LA_1LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_042_11 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LE0RD_0LE0RB_1LF---_0LA0RG_0RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1RE0LD_0RE0LB_1RF---_0RA0LG_0LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_042_12 : ~halts (TM_from_str "1RB0LC_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RA0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LA0LG_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_042_13 : ~halts (TM_from_str "1RB0LC_1RC---_1LD1RE_1RG0LC_0RF1RE_0RA1RC_0RF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD1LE_1LG0RC_0LF1LE_0LA1LC_0LF0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_042_14 : ~halts (TM_from_str "1RB0LC_1RC0LA_1RD1LD_1RE0RF_1LF1RG_0RB0LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RA_1LD1RD_1LE0LF_1RF1LG_0LB0RB_0RB---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_042_15 : ~halts (TM_from_str "1RB0LC_1RC0LB_1RD0RG_1LE1RC_0LB0LF_0LD1LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RB_1LD0LG_1RE1LC_0RB0RF_0RD1RE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_042_16 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA1RD_0LE0RG_0LF0LE_1RF0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA1LD_0RE0LG_0RF0RE_1LF0LA_---1LF") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_042_17 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LA1RD_1RE0LG_---1LF_0LG0LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RA1LD_1LE0RG_---1RF_0RG0RF_1LG0LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_042_18 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD---_0LE1LD_0LF1LG_1RF0RD_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD---_0RE1RD_0RF1RG_1LF0LD_0LD0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_042_19 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1LE_1LA0LD_1LC0LF_0LE1LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD1RE_1RA0RD_1RC0RF_0RE1RG_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_042_20 : ~halts (TM_from_str "1RB0LC_1RC0RA_1RD0LF_0RE1LA_1LC1RG_1LA0LC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1LD0RF_0LE1RA_1RC1LG_1RA0RC_1LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_042_21 : ~halts (TM_from_str "1RB0LC_1RC0RA_1RD0LG_0RE---_0RF1LA_1LB1LA_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1LD0RG_0LE---_0LF1RA_1RB1RA_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_042_22 : ~halts (TM_from_str "1RB0LC_1RC0RA_1RD0LG_0RE---_0RF1LA_1LB1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1LD0RG_0LE---_0LF1RA_1RB1RD_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_042_23 : ~halts (TM_from_str "1RB0LC_1RC0RA_1RD0LG_0RE---_0RF1LA_1LB1RA_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1LD0RG_0LE---_0LF1RA_1RB1LA_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_042_24 : ~halts (TM_from_str "1RB0LC_1RC0RA_1RD0LG_0RE---_0RF1LA_1LB1RF_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1LD0RG_0LE---_0LF1RA_1RB1LF_1RA1RG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
