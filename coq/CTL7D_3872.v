(* CTL7D_3872.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3872) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3872_00 : ~halts (TM_from_str "1RB0RE_1RC---_1RD0RC_1RE0LA_0LF1LC_1LF0LG_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1LD0LC_1LE0RA_0RF1RC_1RF0RG_0RB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3872_01 : ~halts (TM_from_str "1RB0RE_1RC---_1RD1RC_0RE0LF_0RF1RA_1LF0LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC---_1LD1LC_0LE0RF_0LF1LA_1RF0RG_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3872_02 : ~halts (TM_from_str "1RB0RE_1RC0LE_1LD0RC_0LE1RD_1RF0LC_1RA0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RE_1RD0LC_0RE1LD_1LF0RC_1LA0LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3872_03 : ~halts (TM_from_str "1RB0RE_1RC0LE_1RD1RG_1LB0LF_1LD0LD_1LB1LA_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0RE_1LD1LG_1RB0RF_1RD0RD_1RB1RA_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3872_04 : ~halts (TM_from_str "1RB0RE_1RC0RA_1RD1RG_1LE0LB_1LF0LE_0LB0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LA_1LD1LG_1RE0RB_1RF0RE_0RB0RD_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3872_05 : ~halts (TM_from_str "1RB0RE_1RC0RD_1LD---_1LG0LA_1RF0LF_1RD0LB_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LD_1RD---_1RG0RA_1LF0RF_1LD0RB_0RE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3872_06 : ~halts (TM_from_str "1RB0RE_1RC0RE_1LD1RF_1LE0LE_1RB0LD_1RG---_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LE_1RD1LF_1RE0RE_1LB0RD_1LG---_1LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3872_07 : ~halts (TM_from_str "1RB0RE_1RC0RG_1LD0LC_1LE1LC_1RA0RF_1RA1RD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC0LG_1RD0RC_1RE1RC_1LA0LF_1LA1LD_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3872_08 : ~halts (TM_from_str "1RB0RE_1RC1RC_1LD0RA_1RG0LE_1RD1LF_0RF0LB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1LC1LC_1RD0LA_1LG0RE_1LD1RF_0LF0RB_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3872_09 : ~halts (TM_from_str "1RB0RF_0LC---_1LE0RD_1LB1LG_1RA0LC_1RG1LE_0RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC---_1RE0LD_1RB1RG_1LA0RC_1LG1RE_0LE0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3872_10 : ~halts (TM_from_str "1RB0RF_0LC0LB_0RF0LD_0LE0RG_1LF---_1RA0RA_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC0RB_0LF0RD_0RE0LG_1RF---_1LA0LA_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3872_11 : ~halts (TM_from_str "1RB0RF_0LC1LA_1RD1LC_1RE0LD_1RA1RG_1RC1LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RA_1LD1RC_1LE0RD_1LA1LG_1LC1RE_---0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3872_12 : ~halts (TM_from_str "1RB0RF_0LC1LC_1RD1LC_1RG1LE_---0LF_0RB0LD_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1RC_1LD1RC_1LG1RE_---0RF_0LB0RD_1RC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3872_13 : ~halts (TM_from_str "1RB0RF_0RC---_0LD0RA_0LE1LG_0LF0RC_1LG1RG_1RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_0RD0LA_0RE1RG_0RF0LC_1RG1LG_1LC1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3872_14 : ~halts (TM_from_str "1RB0RF_0RC---_0RD0RC_1LE1RE_0LE0LF_1RA0LG_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_0LD0LC_1RE1LE_0RE0RF_1LA0RG_1RF1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3872_15 : ~halts (TM_from_str "1RB0RF_0RC---_1RD0RA_1RE1LA_1LF1LC_0LG1LF_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC---_1LD0LA_1LE1RA_1RF1RC_0RG1RF_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3872_16 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD---_1RE0LG_1LF1LG_1LD0LE_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1LD---_1LE0RG_1RF1RG_1RD0RE_1RE0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3872_17 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LD_1RE1LG_1LF1LB_0LC1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_1LD0RD_1LE1RG_1RF1RB_0RC1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3872_18 : ~halts (TM_from_str "1RB0RF_0RC0RE_1LD1LG_1LB0LC_---0LF_1LC0RG_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LE_1RD1RG_1RB0RC_---0RF_1RC0LG_1LA0LD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3872_19 : ~halts (TM_from_str "1RB0RF_0RC0RG_1RD0LC_0LE1RA_1LC1LE_0RE0LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LG_1LD0RC_0RE1LA_1RC1RE_0LE0RF_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3872_20 : ~halts (TM_from_str "1RB0RF_0RC1LG_1LD1RA_1LE1LA_1RA0LD_1RG0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RG_1RD1LA_1RE1RA_1LA0RD_1LG0RA_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3872_21 : ~halts (TM_from_str "1RB0RF_0RC1RB_1LD0RA_1LE0RG_1LA1RA_0RD0LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1LB_1RD0LA_1RE0LG_1RA1LA_0LD0RC_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3872_22 : ~halts (TM_from_str "1RB0RF_1LB0RC_1LE0LD_1LC1LG_1RE0RF_---1RA_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB0LC_1RE0RD_1RC1RG_1LE0LF_---1LA_0RD1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3872_23 : ~halts (TM_from_str "1RB0RF_1LB0RC_1LE0LD_1LC1LG_1RE1LF_---1RA_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RB0LC_1RE0RD_1RC1RG_1LE1RF_---1LA_0RD1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3872_24 : ~halts (TM_from_str "1RB0RF_1LC---_1RD0LC_1RE1LD_1RG0RF_1RA0LB_0LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC---_1LD0RC_1LE1RD_1LG0LF_1LA0RB_0RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
