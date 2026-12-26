(* CTL7D_1281.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1281) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1281_00 : ~halts (TM_from_str "1RB1LG_0RC0RE_1LC0LD_1RB1LD_1RF0LC_---1RA_0LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LE_1RC0RD_1LB1RD_1LF0RC_---1LA_0RC1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1281_01 : ~halts (TM_from_str "1RB1LG_0RC0RE_1RD0LE_1RE0RA_1LC1RF_1LC0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LE_1LD0RE_1LE0LA_1RC1LF_1RC0RA_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1281_02 : ~halts (TM_from_str "1RB1LG_0RC0RE_1RD1RA_1LE0RF_0LA0LD_0LE---_1RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LE_1LD1LA_1RE0LF_0RA0RD_0RE---_1LB0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1281_03 : ~halts (TM_from_str "1RB1LG_0RC0RE_1RD1RA_1LE0RF_0LA0LD_0LE---_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LE_1LD1LA_1RE0LF_0RA0RD_0RE---_1LG0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1281_04 : ~halts (TM_from_str "1RB1LG_0RC0RF_0RD0LF_0RE---_1RF1RC_1LA0LC_0LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_0LD0RF_0LE---_1LF1LC_1RA0RC_0RD1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1281_05 : ~halts (TM_from_str "1RB1LG_0RC0RF_0RD0LF_0RE---_1RF1RC_1LA0LC_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_0LD0RF_0LE---_1LF1LC_1RA0RC_1LA1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1281_06 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LC0LD_1LE0LA_1LA1RE_---1RB_0RC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1RC0RD_1RE0RA_1RA1LE_---1LB_0LC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1281_07 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD0LA_1LE1RG_0RF1LC_---1RB_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1RD0RA_1RE1LG_0LF1RC_---1LB_1RA1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1281_08 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD0RA_0RE0LA_1LA1LF_1LE0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1RD0LA_0LE0RA_1RA1RF_1RE0RC_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1281_09 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD0RA_1LE0LA_1LA1LF_1LE0LC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1RD0LA_1RE0RA_1RA1RF_1RE0RC_0RB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1281_10 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD0RE_1RC1LF_1RD0LG_---1LC_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1RD0LE_1LC1RF_1LD0RG_---1RC_0RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1281_11 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD1LF_1LE0LA_0LA0LF_1RB0LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1RD1RF_1RE0RA_0RA0RF_1LB0RD_0RD---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1281_12 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD1LF_1LE0LA_0RB0LF_1RB0LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1RD1RF_1RE0RA_0LB0RF_1LB0RD_1LC---") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1281_13 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD1RA_0RE0LD_1LD1LF_0LA---_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1RD1LA_0LE0RD_1RD1RF_0RA---_1LB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1281_14 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD1RB_0LE0RA_---1LA_1LC0LA_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1RD1LB_0RE0LA_---1RA_1RC0RA_0RA0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1281_15 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD1RB_1LE0LE_1RB0LF_1RC0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1RD1LB_1RE0RE_1LB0RF_1LC0RA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1281_16 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD1RB_1LE0RA_0RB0LF_1RC0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1RD1LB_1RE0LA_0LB0RF_1LC0RA_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1281_17 : ~halts (TM_from_str "1RB1LG_0RC0RF_1RD0LF_1RE0RA_1LC0LA_1LC1RE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1LD0RF_1LE0LA_1RC0RA_1RC1LE_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1281_18 : ~halts (TM_from_str "1RB1LG_0RC0RF_1RD1RA_1LE0LA_0LA0LD_0RC---_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1LD1LA_1RE0RA_0RA0RD_0LC---_1LG0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1281_19 : ~halts (TM_from_str "1RB1LG_0RC0RF_1RD1RA_1LE0LA_0LA0LD_1LB---_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1LD1LA_1RE0RA_0RA0RD_1RB---_1LG0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1281_20 : ~halts (TM_from_str "1RB1LG_0RC0RG_0LD---_1LE0RA_1LF1LE_1LG0LF_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LG_0RD---_1RE0LA_1RF1RE_1RG0RF_1LD0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1281_21 : ~halts (TM_from_str "1RB1LG_0RC0RG_0LD0RD_1LE---_0RA0LF_0LE1LA_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LG_0RD0LD_1RE---_0LA0RF_0RE1RA_1LE1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1281_22 : ~halts (TM_from_str "1RB1LG_0RC0RG_0LD1RB_1RE0RD_1LF1RC_0LA0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LG_0RD1LB_1LE0LD_1RF1LC_0RA0RE_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1281_23 : ~halts (TM_from_str "1RB1LG_0RC0RG_0RD1RA_1LE1RD_1LF0LA_0LA---_0RE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LG_0LD1LA_1RE1LD_1RF0RA_0RA---_0LE1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1281_24 : ~halts (TM_from_str "1RB1LG_0RC0RG_1RD0LE_1LC0RA_0LF---_1LD0LD_1LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LG_1LD0RE_1RC0LA_0RF---_1RD0RD_1RF1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
