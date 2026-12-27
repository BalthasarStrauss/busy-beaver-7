(* CTL7D_3316.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3316) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3316_00 : ~halts (TM_from_str "1RB0RF_1LC1RD_1LA0LC_0RE1RG_0RF0LA_1RA1LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LD_1RA0RC_0LE1LG_0LF0RA_1LA1RD_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3316_01 : ~halts (TM_from_str "1RB0RF_1LC1RF_1LD0LD_0LE0LC_1RE0RB_1LD1RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LF_1RD0RD_0RE0RC_1LE0LB_1RD1LG_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3316_02 : ~halts (TM_from_str "1RB0RF_1RC---_0RD1RC_1RE1LD_0LF0RB_1RA0LG_1LF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_0LD1LC_1LE1RD_0RF0LB_1LA0RG_1RF0RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3316_03 : ~halts (TM_from_str "1RB0RF_1RC---_1LD0LF_1RA0LE_1LD1RC_1RG1LD_0RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD0RF_1LA0RE_1RD1LC_1LG1RD_0LD0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3316_04 : ~halts (TM_from_str "1RB0RF_1RC---_1RD0RG_1LE1RB_1LF0LE_0LA1LG_1RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1LD0LG_1RE1LB_1RF0RE_0RA1RG_1LA1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3316_05 : ~halts (TM_from_str "1RB0RF_1RC0LC_1LD0LB_1LE1LC_1RA---_1RC1RG_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RC_1RD0RB_1RE1RC_1LA---_1LC1LG_1LE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3316_06 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD0RA_1LB---_1RG0LF_1LB0LG_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_1LD0LA_1RB---_1LG0RF_1RB0RG_1RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3316_07 : ~halts (TM_from_str "1RB0RF_1RC0LE_1RD1RA_1LB0LE_0LD0RC_0LC0RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RE_1LD1LA_1RB0RE_0RD0LC_0RC0LG_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3316_08 : ~halts (TM_from_str "1RB0RF_1RC0LF_0RD0RB_1LE1LB_0LA1LG_0LD1RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RF_0LD0LB_1RE1RB_0RA1RG_0RD1LD_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3316_09 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD0RA_0LA0LE_1RD1LD_0LD1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD0LA_0RA0RE_1LD1RD_0RD1LG_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3316_10 : ~halts (TM_from_str "1RB0RF_1RC0RD_1RD0RB_1LE1LD_1RA1LB_1RG0LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LD_1LD0LB_1RE1RD_1LA1RB_1LG0RD_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3316_11 : ~halts (TM_from_str "1RB0RF_1RC0RG_1LD0LA_1RA0LE_1LG1LD_0RD---_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LG_1RD0RA_1LA0RE_1RG1RD_0LD---_0RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3316_12 : ~halts (TM_from_str "1RB0RF_1RC1LB_1LD1LC_1RE0LB_---1RA_0RG1RA_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RB_1RD1RC_1LE0RB_---1LA_0LG1LA_0LA1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3316_13 : ~halts (TM_from_str "1RB0RF_1RC1LC_0LD1RA_---0LE_1LB1LE_1RG1RG_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RC_0RD1LA_---0RE_1RB1RE_1LG1LG_0LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3316_14 : ~halts (TM_from_str "1RB0RF_1RC1LG_0RD---_1LE0RG_1LF1LF_1LG0LE_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1RG_0LD---_1RE0LG_1RF1RF_1RG0RE_0RB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3316_15 : ~halts (TM_from_str "1RB0RF_1RC1RB_1LD0LD_1RE1LC_0RB1RA_1LD1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC1LB_1RD0RD_1LE1RC_0LB1LA_1RD1LG_---1LD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3316_16 : ~halts (TM_from_str "1RB0RG_0LC0LD_---1LD_1RE0LE_1RF1LB_1LG0LA_1RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0RD_---1RD_1LE0RE_1LF1RB_1RG0RA_1LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3316_17 : ~halts (TM_from_str "1RB0RG_0LC0RD_---0LD_0RE1RE_1RF0LG_1LG1LB_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC0LD_---0RD_0LE1LE_1LF0RG_1RG1RB_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3316_18 : ~halts (TM_from_str "1RB0RG_0LC1RF_---1LD_1LE1LG_1LF0LD_1RA1RC_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LF_---1RD_1RE1RG_1RF0RD_1LA1LC_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3316_19 : ~halts (TM_from_str "1RB0RG_0LC1RF_---1RD_1LE0LE_1LF1LD_1RG0RC_0LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LF_---1LD_1RE0RE_1RF1RD_1LG0LC_0RA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3316_20 : ~halts (TM_from_str "1RB0RG_0RC---_1LD0LA_1RE0LD_1LC0RF_0RG1LF_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC---_1RD0RA_1LE0RD_1RC0LF_0LG1RF_1RE1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3316_21 : ~halts (TM_from_str "1RB0RG_0RC0LF_1LD1RA_0LE0LB_0LA1LE_---1RA_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_1RD1LA_0RE0RB_0RA1RE_---1LA_1RC0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3316_22 : ~halts (TM_from_str "1RB0RG_0RC0LF_1RD0LA_1RE0RD_1LB0RA_0LB0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RF_1LD0RA_1LE0LD_1RB0LA_0RB0RE_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3316_23 : ~halts (TM_from_str "1RB0RG_0RC0RC_1RD1RD_0LE0RF_1RA1LF_1LE0LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LC_1LD1LD_0RE0LF_1LA1RF_1RE0RC_---1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3316_24 : ~halts (TM_from_str "1RB0RG_0RC0RF_1LD0LF_1LE1LF_1RF0LD_1RA0LD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_1RD0RF_1RE1RF_1LF0RD_1LA0RD_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
