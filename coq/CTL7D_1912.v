(* CTL7D_1912.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1912) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1912_00 : ~halts (TM_from_str "1RB1RF_1RC0RA_0RD0LG_0LE1LB_1LA0LC_1RB1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_0LD0RG_0RE1RB_1RA0RC_1LB1RG_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1912_01 : ~halts (TM_from_str "1RB1RF_1RC0RA_0RD1LG_1RE0RG_1LA0LE_---1LE_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_0LD1RG_1LE0LG_1RA0RE_---1RE_1LC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1912_02 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD---_0LE1LE_1LF1LD_1LG0LB_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD---_0RE1RE_1RF1RD_1RG0RB_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1912_03 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0LA_1RC1LE_0LF0LD_1RB1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD0RA_1LC1RE_0RF0RD_1LB1RG_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1912_04 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0LG_0RA0LE_0LC1LE_0RD---_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD0RG_0LA0RE_0RC1RE_0LD---_0LE0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1912_05 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0LG_0RA0LE_0LC1LE_0RD---_1LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD0RG_0LA0RE_0RC1RE_0LD---_1RD0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1912_06 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0LG_1LE0LD_1LA0LC_1LC---_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD0RG_1RE0RD_1RA0RC_1RC---_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1912_07 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0RC_0LB0LE_1RB0LD_0RG---_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD0LC_0RB0RE_1LB0RD_0LG---_1LE1RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1912_08 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0RC_1RB0LE_1LD0LE_0RE0RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD0LC_1LB0RE_1RD0RE_0LE0LG_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1912_09 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1LA_0LE0LD_1LA1LE_0RG1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1RA_0RE0RD_1RA1RE_0LG1LA_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1912_10 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1LA_1LE0LE_1RB0LD_0RD0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1RA_1RE0RE_1LB0RD_0LD0LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1912_11 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1LA_1LE0LE_1RB0LD_1RB0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1RA_1RE0RE_1LB0RD_1LB0LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1912_12 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1LA_1LE0LE_1RB0LD_1RD0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1RA_1RE0RE_1LB0RD_1LD0LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1912_13 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1LE_0LC0RD_1LA0LG_0RE0LA_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1RE_0RC0LD_1RA0RG_0LE0RA_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1912_14 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1LE_0LC0RD_1LA0LG_1LA0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1RE_0RC0LD_1RA0RG_1RA0LE_0RC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1912_15 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1LE_1RA0LC_1LC0RC_0RG1RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1RE_1LA0RC_1RC0LC_0LG1LB_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1912_16 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1LE_1RA0LC_1LC0RC_1RG1RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1RE_1LA0RC_1RC0LC_1LG1LB_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1912_17 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1LE_1RA0LC_1LC0RG_0RG1RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1RE_1LA0RC_1RC0LG_0LG1LB_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1912_18 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1LE_1RA0LC_1LC0RG_1RG1RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1RE_1LA0RC_1RC0LG_1LG1LB_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1912_19 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1LE_1RA0LC_1LC1LC_0RG1RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1RE_1LA0RC_1RC1RC_0LG1LB_---1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1912_20 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1LE_1RA0LC_1LC1LC_1RG1RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1RE_1LA0RC_1RC1RC_1LG1LB_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1912_21 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1LE_1RA0LC_1RC1LC_0RG1RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1RE_1LA0RC_1LC1RC_0LG1LB_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1912_22 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1LE_1RA0LC_1RC1LC_1RG1RB_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1RE_1LA0RC_1LC1RC_1LG1LB_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1912_23 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1RA_0LE0LD_1LA1LE_0RG1RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1LA_0RE0RD_1RA1RE_0LG1LA_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1912_24 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD1RB_1RC1LE_0LF0LD_1RB0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD1LB_1LC1RE_0RF0RD_1LB0RG_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
