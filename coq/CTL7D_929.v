(* CTL7D_929.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 929) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_929_00 : ~halts (TM_from_str "1RB1LB_1RC0LG_0LD0RA_0LE1LD_1RB1LF_0LA1LE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RG_0RD0LA_0RE1RD_1LB1RF_0RA1RE_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_929_01 : ~halts (TM_from_str "1RB1LB_1RC0LG_0LD0RB_0LF1LE_1RD1RE_---1LA_1LB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RG_0RD0LB_0RF1RE_1LD1LE_---1RA_1RB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_929_02 : ~halts (TM_from_str "1RB1LB_1RC0LG_0LD1RB_0LA1LE_---0LF_0RB0RC_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RG_0RD1LB_0RA1RE_---0RF_0LB0LC_1RA1LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_929_03 : ~halts (TM_from_str "1RB1LB_1RC0LG_0LD1RB_0RB1LE_---0LF_0RB0LA_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RG_0RD1LB_0LB1RE_---0RF_0LB0RA_1RA1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_929_04 : ~halts (TM_from_str "1RB1LB_1RC0LG_0LD1RB_1LA1LE_---0LF_0RB0LA_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RG_0RD1LB_1RA1RE_---0RF_0LB0RA_0LC1LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_929_05 : ~halts (TM_from_str "1RB1LB_1RC0LG_0LD1RB_1RF1LE_---0LF_0RB0LA_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RG_0RD1LB_1LF1RE_---0RF_0LB0RA_1RA0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_929_06 : ~halts (TM_from_str "1RB1LB_1RC0LG_0RD0RF_1RE0RD_1LF1LA_0LA0LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RG_0LD0LF_1LE0LD_1RF1RA_0RA0RE_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_929_07 : ~halts (TM_from_str "1RB1LB_1RC0LG_1LD0RA_1LF1LE_---0LF_1LB0RG_1LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RG_1RD0LA_1RF1RE_---0RF_1RB0LG_1RC1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_929_08 : ~halts (TM_from_str "1RB1LB_1RC0LG_1LD0RC_1LF0RE_0LA1RD_1LC0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RG_1RD0LC_1RF0LE_0RA1LD_1RC0RE_1RC---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_929_09 : ~halts (TM_from_str "1RB1LB_1RC0LG_1RD0RA_1RE1LA_1LF---_1LG1LF_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0RG_1LD0LA_1LE1RA_1RF---_1RG1RF_1RB0RD") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_929_10 : ~halts (TM_from_str "1RB1LB_1RC0RA_0LD0LG_1LE1LD_0RF0LC_0RA1RF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LA_0RD0RG_1RE1RD_0LF0RC_0LA1LF_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_929_11 : ~halts (TM_from_str "1RB1LB_1RC0RA_1LD0LC_0RE1LE_1LA1RF_0RG1LB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LA_1RD0RC_0LE1RE_1RA1LF_0LG1RB_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_929_12 : ~halts (TM_from_str "1RB1LB_1RC0RB_1LD0RE_1LF0LC_1RB---_1RG1RF_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LB_1RD0LE_1RF0RC_1LB---_1LG1LF_0RA0RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_929_13 : ~halts (TM_from_str "1RB1LB_1RC0RC_1LD0RA_1LE0LD_1LF0LC_0RA0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LC_1RD0LA_1RE0RD_1RF0RC_0LA0RG_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_929_14 : ~halts (TM_from_str "1RB1LB_1RC0RC_1RD1LE_0LA0RF_0LE1LA_1RG1RB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LC_1LD1RE_0RA0LF_0RE1RA_1LG1LB_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_929_15 : ~halts (TM_from_str "1RB1LB_1RC0RC_1RD1RF_1LE---_0LA1LE_1LG1RA_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LC_1LD1LF_1RE---_0RA1RE_1RG1LA_1LD0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_929_16 : ~halts (TM_from_str "1RB1LB_1RC0RD_0LB1LG_1RE0LE_1RF1LG_1LA0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LD_0RB1RG_1LE0RE_1LF1RG_1RA0RB_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_929_17 : ~halts (TM_from_str "1RB1LB_1RC0RD_0LD0RE_1LF0LE_1RG1LC_0LB1RB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LD_0RD0LE_1RF0RE_1LG1RC_0RB1LB_1LA---") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_929_18 : ~halts (TM_from_str "1RB1LB_1RC0RD_0LD0RE_1LF0LE_1RG1LC_0LB1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LD_0RD0LE_1RF0RE_1LG1RC_0RB1LF_1LA---") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_929_19 : ~halts (TM_from_str "1RB1LB_1RC0RD_1LD1RG_---1RE_1LC0LF_0LA1LF_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LD_1RD1LG_---1LE_1RC0RF_0RA1RF_1RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_929_20 : ~halts (TM_from_str "1RB1LB_1RC0RD_1LD1RG_---1RE_1RA0LF_0LA1LF_1LE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LD_1RD1LG_---1LE_1LA0RF_0RA1RF_1RE0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_929_21 : ~halts (TM_from_str "1RB1LB_1RC0RE_1RD0RA_0LE0LD_1RF1LE_1RG0LD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LE_1LD0LA_0RE0RD_1LF1RE_1LG0RD_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_929_22 : ~halts (TM_from_str "1RB1LB_1RC0RE_1RD1LA_1LE0LF_1RB0LD_1LG1LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LE_1LD1RA_1RE0RF_1LB0RD_1RG1RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_929_23 : ~halts (TM_from_str "1RB1LB_1RC0RF_0LD1RE_0LA1LD_1LG1RA_---1RG_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LF_0RD1LE_0RA1RD_1RG1LA_---1LG_1RC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_929_24 : ~halts (TM_from_str "1RB1LB_1RC0RF_0LD1RE_0LA1LD_1LG1RA_---1RG_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LF_0RD1LE_0RA1RD_1RG1LA_---1LG_1LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
