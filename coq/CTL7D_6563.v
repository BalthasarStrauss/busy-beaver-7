(* CTL7D_6563.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6563) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6563_00 : ~halts (TM_from_str "1RB1LE_0RC1LC_1RD0RD_1RE0LA_1LA1LF_0LG1RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RC_1LD0LD_1LE0RA_1RA1RF_0RG1LD_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6563_01 : ~halts (TM_from_str "1RB1LE_0RC1LC_1RD0RD_1RE0LA_1LA1LF_1LG1RD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RC_1LD0LD_1LE0RA_1RA1RF_1RG1LD_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6563_02 : ~halts (TM_from_str "1RB1LF_0RC0LA_1RD---_1RE0LB_1LA0RE_0RB1LG_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0RA_1LD---_1LE0RB_1RA0LE_0LB1RG_1LF0RE") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6563_03 : ~halts (TM_from_str "1RB1LF_1LC0LE_1LB1RD_0RF0RB_0LD---_1RG0RG_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_1RB1LD_0LF0LB_0RD---_1LG0LG_0LA0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6563_04 : ~halts (TM_from_str "1RB1LF_1LC1RC_1LA1RD_0RC0LE_0LA1LB_1RB1LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LC_1RA1LD_0LC0RE_0RA1RB_1LB1RG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6563_05 : ~halts (TM_from_str "1RB1LF_1RC0RE_1LD0RG_1LA0LD_1RA1LE_1RE0RD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LE_1RD0LG_1RA0RD_1LA1RE_1LE0LD_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6563_06 : ~halts (TM_from_str "1RB1LG_1LB0LC_1LD0RE_1RE0LD_1LF0RC_0LC0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RB0RC_1RD0LE_1LE0RD_1RF0LC_0RC0RA_---0LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6563_07 : ~halts (TM_from_str "1RB1LG_1LC---_---0LD_1LE0RF_1RF0LE_0LA0RD_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_---0RD_1RE0LF_1LF0RE_0RA0LD_1LD0RC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6563_08 : ~halts (TM_from_str "1RB1LG_1LC0RE_---1LD_1LA1LD_0RF1RB_1LG1LD_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_---1RD_1RA1RD_0LF1LB_1RG1RD_0RD1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6563_09 : ~halts (TM_from_str "1RB1LG_1RC1RF_1LD1LE_0LF0LE_0LC0RF_0RB0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LF_1RD1RE_0RF0RE_0RC0LF_0LB0RA_1LD---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6563_10 : ~halts (TM_from_str "1RB1RA_0LC0RD_0RB1LC_1RE1LG_0RF1RG_1RA---_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC0LD_0LB1RC_1LE1RG_0LF1LG_1LA---_0RA0RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6563_11 : ~halts (TM_from_str "1RB1RA_0RC0RG_1RD0LE_1LE---_1LF1LE_0RB0LE_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LG_1LD0RE_1RE---_1RF1RE_0LB0RE_1LA1LB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6563_12 : ~halts (TM_from_str "1RB1RA_1RC1LG_1LC0RD_0RA1LE_0LF---_0LD0LB_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RG_1RC0LD_0LA1RE_0RF---_0RD0RB_0RD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6563_13 : ~halts (TM_from_str "1RB1RB_1LC0RC_1LE1RD_1RG0RB_1LF0LC_0RA1LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LC_1RE1LD_1LG0LB_1RF0RC_0LA1RB_---1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6563_14 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0LD_0LE1RG_0LF1LE_0RG1RD_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0RD_0RE1LG_0RF1RE_0LG1LD_0LA1RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6563_15 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0LG_0LE1RG_0RF1LE_0RA1LD_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0RG_0RE1LG_0LF1RE_0LA1RD_0LA1LG") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6563_16 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0RA_0LE1RF_0RF1LE_0RA1LG_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0LA_0RE1LF_0LF1RE_0LA1RG_0RE0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6563_17 : ~halts (TM_from_str "1RB1RC_0RC---_1RD0RA_0LE1RG_0RF1LE_0RA1LD_0LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_1LD0LA_0RE1LG_0LF1RE_0LA1RD_0RF1LF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6563_18 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD1RD_0LE0RF_1RA0LD_1LD0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LG_1RD1LD_0RE0LF_1LA0RD_1RD0RE_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6563_19 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD1RD_0LE0RF_1RC0LD_1LD0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LG_1RD1LD_0RE0LF_1LC0RD_1RD0RG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6563_20 : ~halts (TM_from_str "1RB1RC_0RC0RG_1LD1RD_0LE0RF_1RF0LD_1LD0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC0LG_1RD1LD_0RE0LF_1LF0RD_1RD0RG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6563_21 : ~halts (TM_from_str "1RB1RC_1LA0LD_0RF1LD_1LA0RE_1RA0LF_1LB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RD_0LF1RD_1RA0LE_1LA0RF_1RB0LG_1LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6563_22 : ~halts (TM_from_str "1RB1RC_1LA0LD_0RF1LD_1LA0RE_1RA0LF_1LB1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RD_0LF1RD_1RA0LE_1LA0RF_1RB1LG_0RD---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6563_23 : ~halts (TM_from_str "1RB1RC_1LA0LE_0RE0LD_0RF1LB_1RG0RF_1RA---_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RE_0LE0RD_0LF1RB_1LG0LF_1LA---_0RC1RD") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6563_24 : ~halts (TM_from_str "1RB1RC_1LA0LF_0RF0LD_1LA1LE_1LA0LD_1LE0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA0RF_0LF0RD_1RA1RE_1RA0RD_1RE0LG_1LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
