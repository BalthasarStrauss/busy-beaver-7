(* CTL7D_2935.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2935) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2935_00 : ~halts (TM_from_str "1RB0RF_0RC0LB_1LD0RA_0LE---_0LG1LF_0LG0RG_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RB_1RD0LA_0RE---_0RG1RF_0RG0LG_1RB1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2935_01 : ~halts (TM_from_str "1RB0RF_0RC0LE_1LD---_1LE0RG_1LF0RB_1RG0LB_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RE_1RD---_1RE0LG_1RF0LB_1LG0RB_0LA1LD") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2935_02 : ~halts (TM_from_str "1RB0RF_0RC0LE_1RD0RG_1LE1LA_0RA1LD_---1RC_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0RE_1LD0LG_1RE1RA_0LA1RD_---1LC_0LE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2935_03 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD0RG_1LE0LE_1RB0LD_0LD0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1RD0LG_1RE0RE_1LB0RD_0RD0RD_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2935_04 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD---_0RE0LD_1LF1LE_1LG0LD_1RB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1LD---_0LE0RD_1RF1RE_1RG0RD_1LB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2935_05 : ~halts (TM_from_str "1RB0RF_0RC1LG_1LD1RC_0RE0LG_---1LF_1LA1LD_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RG_1RD1LC_0LE0RG_---1RF_1RA1RD_1RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2935_06 : ~halts (TM_from_str "1RB0RF_1LC---_0LG1LD_1RE0LD_1RG1RA_1RA1RG_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_0RG1RD_1LE0RD_1LG1LA_1LA1LG_1RG1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2935_07 : ~halts (TM_from_str "1RB0RF_1LC---_1RA0LD_0LE1LE_1LC0LF_0RC1RG_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1LA0RD_0RE1RE_1RC0RF_0LC1LG_1RD0LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2935_08 : ~halts (TM_from_str "1RB0RF_1LC---_1RA1LD_0RE0LA_1RA0LB_1RG1LC_1LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1LA1RD_0LE0RA_1LA0RB_1LG1RC_1RD1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2935_09 : ~halts (TM_from_str "1RB0RF_1LC0LE_1RA1LD_1RE1LB_0LG0RF_0LC1RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RE_1LA1RD_1LE1RB_0RG0LF_0RC1LA_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2935_10 : ~halts (TM_from_str "1RB0RF_1LC0LG_1RE1LD_1LB0RB_1RC0RA_---1RE_1LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0RG_1LE1RD_1RB0LB_1LC0LA_---1LE_1RD1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2935_11 : ~halts (TM_from_str "1RB0RF_1LC0RA_1RA0LD_0LC1RE_0RF1RG_1LD0RD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LA_1LA0RD_0RC1LE_0LF1LG_1RD0LD_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2935_12 : ~halts (TM_from_str "1RB0RF_1LC0RF_---0LD_1LE1LG_1RA1LE_1RA0LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_---0RD_1RE1RG_1LA1RE_1LA0RG_1RF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2935_13 : ~halts (TM_from_str "1RB0RF_1LC0RF_0LF0LD_0LE1LC_0LF0RD_1RA1LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_0RF0RD_0RE1RC_0RF0LD_1LA1RG_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2935_14 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RD0RC_0LD1LE_1LF0LC_1RA0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1LD0LC_0RD1RE_1RF0RC_1LA0RE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2935_15 : ~halts (TM_from_str "1RB0RF_1LC1LA_0LA0LD_1RE0LE_0RB0LG_1LC1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RA_0RA0RD_1LE0RE_0LB0RG_1RC1LE_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2935_16 : ~halts (TM_from_str "1RB0RF_1LC1LB_0LE0RD_1LG1LC_1LF0LD_1RA1LF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RB_0RE0LD_1RG1RC_1RF0RD_1LA1RF_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2935_17 : ~halts (TM_from_str "1RB0RF_1LC1LE_0LD0LB_1RA1RB_0LG0LA_1RA0LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1RE_0RD0RB_1LA1LB_0RG0RA_1LA0RC_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2935_18 : ~halts (TM_from_str "1RB0RF_1LC1RA_0LE0LD_0LB0RD_1RA0LG_0RE---_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LA_0RE0RD_0RB0LD_1LA0RG_0LE---_0LD0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2935_19 : ~halts (TM_from_str "1RB0RF_1LC1RB_1RE1LD_1LC0LC_1LG1LF_1LA1RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LB_1LE1RD_1RC0RC_1RG1RF_1RA1LA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2935_20 : ~halts (TM_from_str "1RB0RF_1LC1RE_---1LD_1LE0LA_1RA1LG_0LA1LA_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_---1RD_1RE0RA_1LA1RG_0RA1RA_0RC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2935_21 : ~halts (TM_from_str "1RB0RF_1RC---_1LD1RE_1RA0LC_1LD0LF_1RG1LD_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC---_1RD1LE_1LA0RC_1RD0RF_1LG1RD_0LD0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2935_22 : ~halts (TM_from_str "1RB0RF_1RC0LB_1LD0RD_1RE1LB_1RA1LA_---1RG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_1RD0LD_1LE1RB_1LA1RA_---1LG_0LB0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2935_23 : ~halts (TM_from_str "1RB0RF_1RC0LB_1LD1RE_1RB1LB_1RA1LA_---1RG_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_1RD1LE_1LB1RB_1LA1RA_---1LG_1RD0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2935_24 : ~halts (TM_from_str "1RB0RF_1RC0LD_0RD1LE_0LE0RG_1LF0LD_1RA0LC_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RD_0LD1RE_0RE0LG_1RF0RD_1LA0RC_0LE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
