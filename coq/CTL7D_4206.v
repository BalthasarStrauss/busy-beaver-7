(* CTL7D_4206.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4206) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4206_00 : ~halts (TM_from_str "1RB0RB_0RC0LE_0LD1RF_1LD0LE_1RB0LE_1RA0RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RE_0RD1LF_1RD0RE_1LB0RE_1LA0LG_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4206_01 : ~halts (TM_from_str "1RB0RB_0RC0RE_0LD0RA_1LE1LF_1RC1LD_0RG---_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LE_0RD0LA_1RE1RF_1LC1RD_0LG---_0RB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4206_02 : ~halts (TM_from_str "1RB0RB_0RC1RA_1LD1RG_0LE0LF_1RA1LF_1RD0LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LA_1RD1LG_0RE0RF_1LA1RF_1LD0RD_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4206_03 : ~halts (TM_from_str "1RB0RB_1LA1LC_0RD1LE_0RB1RD_1LC1LF_0LE0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RA1RC_0LD1RE_0LB1LD_1RC1RF_0RE0RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4206_04 : ~halts (TM_from_str "1RB0RB_1LC0RF_0LD0RD_1RA1LE_0LC0LG_1RA1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_0RD0LD_1LA1RE_0RC0RG_1LA1LA_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4206_05 : ~halts (TM_from_str "1RB0RB_1LC0RF_1LD0RA_1LE1LB_1LF0LC_1RC0LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_1RD0LA_1RE1RB_1RF0RC_1LC0RG_0LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4206_06 : ~halts (TM_from_str "1RB0RB_1LC0RG_1RB0LD_0LE0LD_1RE1LF_---0LA_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_1LB0RD_0RE0RD_1LE1RF_---0RA_1RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4206_07 : ~halts (TM_from_str "1RB0RB_1LC1LF_0LA1RD_0RB1LE_---1RB_0RC0LG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RF_0RA1LD_0LB1RE_---1LB_0LC0RG_1LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4206_08 : ~halts (TM_from_str "1RB0RB_1LC1RD_1LD1LC_1RE1LE_1RF0LE_0RA0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LD_1RD1RC_1LE1RE_1LF0RE_0LA0LG_---1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4206_09 : ~halts (TM_from_str "1RB0RB_1LC1RE_1LF0LD_1LA1LC_1RA1RB_0LG1LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LE_1RF0RD_1RA1RC_1LA1LB_0RG1RD_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4206_10 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LA1LD_0LE0LD_1RF0RB_1RE---_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_0RA1RD_0RE0RD_1LF0LB_1LE---_1LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4206_11 : ~halts (TM_from_str "1RB0RB_1LC1RG_1LD0LD_1LE1LF_1LF---_0LG0LA_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LG_1RD0RD_1RE1RF_1RF---_0RG0RA_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4206_12 : ~halts (TM_from_str "1RB0RB_1RC0LC_1LD1RF_---0LE_0LG1LF_1RA1RD_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RC_1RD1LF_---0RE_0RG1RF_1LA1LD_1LE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4206_13 : ~halts (TM_from_str "1RB0RB_1RC0LF_1LD0RF_0LE0LD_1RE0LF_1LE0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC0RF_1RD0LF_0RE0RD_1LE0RF_1RE0LG_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4206_14 : ~halts (TM_from_str "1RB0RB_1RC1RA_1LD1LF_1RA1LE_1RC0LE_1LG1LC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1LC1LA_1RD1RF_1LA1RE_1LC0RE_1RG1RC_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4206_15 : ~halts (TM_from_str "1RB0RC_0LC0RA_1RF1LD_0LE0LD_1LA0LC_1LC0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LA_1LF1RD_0RE0RD_1RA0RC_1RC0LG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4206_16 : ~halts (TM_from_str "1RB0RC_0LC0RF_1LE1LD_0LB---_1LA0LC_1LC1RG_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LF_1RE1RD_0RB---_1RA0RC_1RC1LG_0LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4206_17 : ~halts (TM_from_str "1RB0RC_0LC0RG_1LE0LD_1RE1RE_0RF0LC_1LC1RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC0LG_1RE0RD_1LE1LE_0LF0RC_1RC1LA_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4206_18 : ~halts (TM_from_str "1RB0RC_0LC1LD_1RA1LB_1LF0RE_0RG1RD_1LB0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0RC1RD_1LA1RB_1RF0LE_0LG1LD_1RB0RA_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4206_19 : ~halts (TM_from_str "1RB0RC_0RC0LB_1LD0RF_1LE0LG_1LF0LD_1RA0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RB_1RD0LF_1RE0RG_1RF0RD_1LA0RC_0LC---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4206_20 : ~halts (TM_from_str "1RB0RC_0RC0LG_1RD0LD_0RE0LG_1LF1RD_1LA0LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RG_1LD0RD_0LE0RG_1RF1LD_1RA0RC_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4206_21 : ~halts (TM_from_str "1RB0RC_0RC0LG_1RD0RF_1RE1LB_1LC0LA_---1LE_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0RG_1LD0LF_1LE1RB_1RC0RA_---1RE_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4206_22 : ~halts (TM_from_str "1RB0RC_0RC0RE_1RD1RA_1LE0LE_0LF1LD_1RB0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LE_1LD1LA_1RE0RE_0RF1RD_1LB0RG_0RA---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4206_23 : ~halts (TM_from_str "1RB0RC_0RC1LF_0RD1RG_1RE1RA_1LB---_1LA1LG_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RF_0LD1LG_1LE1LA_1RB---_1RA1RG_0RB0RF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4206_24 : ~halts (TM_from_str "1RB0RC_0RC1LF_1RD0LD_0RE1LG_1LF1RD_1LA1RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC1RF_1LD0RD_0LE1RG_1RF1LD_1RA1LD_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
