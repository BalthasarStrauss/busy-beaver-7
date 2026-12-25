(* CTL7D_1014.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1014) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1014_00 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RA0LB_---1RE_1RE0RC_0LG0RD_0LE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1LA0RB_---1LE_1LE0LC_0RG0LD_0RE0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1014_01 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RA0RD_0LE1LD_1RF0LF_0RB0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1LA0LD_0RE1RD_1LF0RF_0LB0RG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1014_02 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RA1LB_0RC1RE_1RD0RD_0RG0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1LA1RB_0LC1LE_1LD0LD_0LG0RC_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1014_03 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RB0RA_0LE1LA_1LA0LG_1RC1LE_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1LB0LA_0RE1RA_1RA0RG_1LC1RE_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1014_04 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RC1LD_0LE0LC_0RA1RB_0RG1RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1LC1RD_0RE0RC_0LA1LB_0LG1LE_---1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1014_05 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RD0LC_1LE0RB_0LB0LE_1RG1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1LD0RC_1RE0LB_0RB0RE_1LG1LA_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1014_06 : ~halts (TM_from_str "1RB1LD_1LC1RF_1RG1RA_---0LE_1RF0LF_0RB1LD_1RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1LG1LA_---0RE_1LF0RF_0LB1RD_1LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1014_07 : ~halts (TM_from_str "1RB1LD_1LC1RG_---0RA_1RE1LE_0LF0LD_0RG1LA_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_---0LA_1LE1RE_0RF0RD_0LG1RA_1LC1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1014_08 : ~halts (TM_from_str "1RB1LD_1LC1RG_---1RA_1RF0LE_1LD1LA_1LE0RD_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_---1LA_1LF0RE_1RD1RA_1RE0LD_0LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1014_09 : ~halts (TM_from_str "1RB1LD_1LC1RG_0LD0LB_0RE0LA_1RF0RE_0RA0RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_0RD0RB_0LE0RA_1LF0LE_0LA0LD_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1014_10 : ~halts (TM_from_str "1RB1LD_1LC1RG_0LD0LB_0RE0LA_1RF0RE_0RA0RD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_0RD0RB_0LE0RA_1LF0LE_0LA0LD_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1014_11 : ~halts (TM_from_str "1RB1LD_1LC1RG_0LD0LC_1RD1LE_1LC1RF_1RA0RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_0RD0RC_1LD1RE_1RC1LF_1LA0LE_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1014_12 : ~halts (TM_from_str "1RB1LD_1LC1RG_0LD0LC_1RE0LA_1RF0RA_1RE1RC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_0RD0RC_1LE0RA_1LF0LA_1LE1LC_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1014_13 : ~halts (TM_from_str "1RB1LD_1LC1RG_0LD0LC_1RE1RB_1LF0RB_---0LG_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_0RD0RC_1LE1LB_1RF0LB_---0RG_0LA1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1014_14 : ~halts (TM_from_str "1RB1LD_1LC1RG_0RF0LD_0LE0LA_0LC1LD_0LG1RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_0LF0RD_0RE0RA_0RC1RD_0RG1LB_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1014_15 : ~halts (TM_from_str "1RB1LD_1RC---_0LA0LG_1LG1LE_0RF0LD_0LF1RG_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0RA0RG_1RG1RE_0LF0RD_0RF1LG_1LA0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1014_16 : ~halts (TM_from_str "1RB1LD_1RC---_0LA0RE_0LF1RC_1LD0RB_1RG0LD_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0RA0LE_0RF1LC_1RD0LB_1LG0RD_1LG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1014_17 : ~halts (TM_from_str "1RB1LD_1RC---_0LA0RG_0LF1RE_1LA0RF_1LC1RE_0RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0RA0LG_0RF1LE_1RA0LF_1RC1LE_0LE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1014_18 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1LF_1LE0LD_0LA0LB_0RG0RF_0LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0RA1RF_1RE0RD_0RA0RB_0LG0LF_0RC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1014_19 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1LF_1LE0LD_0LA0LB_0RG0RF_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0RA1RF_1RE0RD_0RA0RB_0LG0LF_0RE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 3)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1014_20 : ~halts (TM_from_str "1RB1LD_1RC---_0LD1LF_1LE0RC_1RF0LA_0RG0LC_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0RD1RF_1RE0LC_1LF0RA_0LG0RC_1LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1014_21 : ~halts (TM_from_str "1RB1LD_1RC---_0RD0RE_1RE0LF_1RF1RA_1RG0LD_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0LD0LE_1LE0RF_1LF1LA_1LG0RD_1RA0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1014_22 : ~halts (TM_from_str "1RB1LD_1RC---_0RD0RF_0LE1LB_0LA1LE_1RC0LG_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0LD0LF_0RE1RB_0RA1RE_1LC0RG_1RF0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1014_23 : ~halts (TM_from_str "1RB1LD_1RC---_0RD0RG_1LE0RF_0LA0RA_1RG0LB_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0LD0LG_1RE0LF_0RA0LA_1LG0RB_1LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1014_24 : ~halts (TM_from_str "1RB1LD_1RC---_0RD1RC_1LE0RF_0LA0RA_1RG0LB_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_0LD1LC_1RE0LF_0RA0LA_1LG0RB_1LA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
