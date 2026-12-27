(* CTL7D_6055.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6055) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6055_00 : ~halts (TM_from_str "1RB1LG_0RC1RB_1LD1RE_0LE0LA_1LF0LD_0RF0RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LB_1RD1LE_0RE0RA_1RF0RD_0LF0LB_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6055_01 : ~halts (TM_from_str "1RB1LG_0RC1RC_1RD0LG_1LE0RE_1RF1LE_---1RB_0RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LC_1LD0RG_1RE0LE_1LF1RE_---1LB_0LC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6055_02 : ~halts (TM_from_str "1RB1LG_1LC0RD_0LB1LD_1LA0RE_1LB0RF_1RE0LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_0RB1RD_1RA0LE_1RB0LF_1LE0RG_1LE---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6055_03 : ~halts (TM_from_str "1RB1LG_1RC0RF_1LD0RF_0LB1LE_0LD0LA_0RB0RC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1RD0LF_0RB1RE_0RD0RA_0LB0LC_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6055_04 : ~halts (TM_from_str "1RB1LG_1RC1LF_1LD0RA_1LA0LE_0LD0LD_---0RC_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1RF_1RD0LA_1RA0RE_0RD0RD_---0LC_1LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6055_05 : ~halts (TM_from_str "1RB1RA_0LC1LC_0RG1LD_0LE1LF_0LF---_1RG0LB_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RC1RC_0LG1RD_0RE1RF_0RF---_1LG0RB_0LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6055_06 : ~halts (TM_from_str "1RB1RA_1LC0LG_---0LD_0RE1LB_1LD1RF_1RE1LA_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RG_---0RD_0LE1RB_1RD1LF_1LE1RA_0RD0LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6055_07 : ~halts (TM_from_str "1RB1RA_1LC0RA_0RB0LD_1LE1LF_0LC0LE_1LG0RB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0LB0RD_1RE1RF_0RC0RE_1RG0LB_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6055_08 : ~halts (TM_from_str "1RB1RA_1LC0RF_1LE1LD_1LC0LD_0RF0LG_---0RA_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_1RE1RD_1RC0RD_0LF0RG_---0LA_0LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6055_09 : ~halts (TM_from_str "1RB1RA_1LC0RG_0LE0RD_1LC1RC_0RF1LB_0RA0RD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_0RE0LD_1RC1LC_0LF1RB_0LA0LD_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6055_10 : ~halts (TM_from_str "1RB1RA_1LC1LE_0LF0LD_0RE0LC_1LF0LF_0RA0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_0RF0RD_0LE0RC_1RF0RF_0LA0RG_---0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6055_11 : ~halts (TM_from_str "1RB1RA_1LC1LE_0LF0LD_0RE0LC_1RA0LF_0RA1LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RE_0RF0RD_0LE0RC_1LA0RF_0LA1RG_---0LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6055_12 : ~halts (TM_from_str "1RB1RA_1LC1RE_1RA0LD_0RC1LE_1LG1LF_0LC0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_1LA0RD_0LC1RE_1RG1RF_0RC0LA_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6055_13 : ~halts (TM_from_str "1RB1RA_1RC0LB_0RD1LC_0RE0RG_0RF1RE_1LF0LA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RB_0LD1RC_0LE0LG_0LF1LE_1RF0RA_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6055_14 : ~halts (TM_from_str "1RB1RA_1RC0LE_1LD0RA_1RF1LE_---0LF_1LC1LG_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_1RD0LA_1LF1RE_---0RF_1RC1RG_0RD0LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6055_15 : ~halts (TM_from_str "1RB1RA_1RC0RA_0LD1RG_0RF1LE_---0LC_0RB1LG_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LA_0RD1LG_0LF1RE_---0RC_0LB1RG_1RF0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6055_16 : ~halts (TM_from_str "1RB1RA_1RC0RB_1RD0RG_0LE---_1LE1LF_0LG0LA_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LB_1LD0LG_0RE---_1RE1RF_0RG0RA_0LE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6055_17 : ~halts (TM_from_str "1RB1RA_1RC0RE_1LD1LC_1LF1LE_1RG0LD_0RB0RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LE_1RD1RC_1RF1RE_1LG0RD_0LB0LC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6055_18 : ~halts (TM_from_str "1RB1RB_0RC0RD_0LD1RG_1LE---_1RC0LF_1LG0LG_0RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0LD_0RD1LG_1RE---_1LC0RF_1RG0RG_0LA1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6055_19 : ~halts (TM_from_str "1RB1RB_1LC0RB_1LF1LD_0LE1LG_1RC---_0LC1RA_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LB_1RF1RD_0RE1RG_1LC---_0RC1LA_0LG0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6055_20 : ~halts (TM_from_str "1RB1RB_1LC0RF_1LD0RD_1LE0LC_1RA0LB_0RE0RG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LF_1RD0LD_1RE0RC_1LA0RB_0LE0LG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6055_21 : ~halts (TM_from_str "1RB1RB_1LC1RB_1RF1LD_1LA1LE_0LF0LC_0RB0RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LB_1LF1RD_1RA1RE_0RF0RC_0LB0LG_0LE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6055_22 : ~halts (TM_from_str "1RB1RB_1LC1RD_0LA1LD_1LE0RB_0RF0LD_---1RG_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LD_0RA1RD_1RE0LB_0LF0RD_---1LG_1RD1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6055_23 : ~halts (TM_from_str "1RB1RB_1RC0LF_1LD0RA_1LG0LE_0RE1LB_0LA0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RF_1RD0LA_1RG0RE_0LE1RB_0RA0LG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6055_24 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD---_1LE1RG_0RB0LF_0LE0LD_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LG_1LD---_1RE1LG_0LB0RF_0RE0RD_0LC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
