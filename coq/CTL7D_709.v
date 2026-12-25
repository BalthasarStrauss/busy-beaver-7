(* CTL7D_709.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 709) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_709_00 : ~halts (TM_from_str "1RB0RF_1LC0RF_1LD1LC_0RE1RE_1RA0LE_---1RG_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_1RD1RC_0LE1LE_1LA0RE_---1LG_1LD1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_709_01 : ~halts (TM_from_str "1RB0RF_1LC0RF_1LF0LD_1RE0LC_1LD---_1RA0RG_0RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_1RF0RD_1LE0RC_1RD---_1LA0LG_0LD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_709_02 : ~halts (TM_from_str "1RB0RF_1LC0RF_1LG0LD_0RE0LC_0LF---_1RA0RD_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_1RG0RD_0LE0RC_0RF---_1LA0LD_1LA1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_709_03 : ~halts (TM_from_str "1RB0RF_1LC0RF_1LG0LD_0RE0LC_0LF---_1RA0RD_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_1RG0RD_0LE0RC_0RF---_1LA0LD_1LB1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_709_04 : ~halts (TM_from_str "1RB0RF_1LC0RF_1LG0LD_1RE0LC_1RB---_1RA0RD_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_1RG0RD_1LE0RC_1LB---_1LA0LD_1LB1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_709_05 : ~halts (TM_from_str "1RB0RF_1LC0RF_1RG0LD_1LE1LE_1RA0LB_1LC---_1RE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_1LG0RD_1RE1RE_1LA0RB_1RC---_1LE0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_709_06 : ~halts (TM_from_str "1RB0RF_1LC0RG_---0LD_1LE1LG_0RF1LB_1RG1RA_1LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_---0RD_1RE1RG_0LF1RB_1LG1LA_1RD1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_709_07 : ~halts (TM_from_str "1RB0RF_1LC0RG_---0LD_1RE0LE_0RF0LB_1LG1RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_---0RD_1LE0RE_0LF0RB_1RG1LE_0RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_709_08 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LD0LC_0LE1RA_1RF1RB_0RD---_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_0RD0RC_0RE1LA_1LF1LB_0LD---_0LB1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_709_09 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LD0LC_1RD1LE_---0LA_1LA0LG_1RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_0RD0RC_1LD1RE_---0RA_1RA0RG_1LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_709_10 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LE0LD_1RE1LG_1RA1RB_0RC---_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_0RE0RD_1LE1RG_1LA1LB_0LC---_0RD0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_709_11 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LF0LD_0LE---_0LC0LB_1RG1RD_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_0RF0RD_0RE---_0RC0RB_1LG1LD_0LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_709_12 : ~halts (TM_from_str "1RB0RF_1LC0RG_0RD0LC_1LE1RD_1LB1RA_1RC1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_0LD0RC_1RE1LD_1RB1LA_1LC1LE_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_709_13 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LA0LD_0LE---_1LF0RE_1LC0LE_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1RA0RD_0RE---_1RF0LE_1RC0RE_1RE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_709_14 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LA0LD_0LE---_1LF1LC_0LC0LE_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1RA0RD_0RE---_1RF1RC_0RC0RE_0LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_709_15 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LD0LB_1RE1RC_---1RA_1RE0LG_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1RD0RB_1LE1LC_---1LA_1LE0RG_1RB0LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_709_16 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LD0LC_0RD0LE_1LF0LE_1RA0LB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1RD0RC_0LD0RE_1RF0RE_1LA0RB_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_709_17 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LD0LD_0LE0LC_0RF0LB_1RA---_0LC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1RD0RD_0RE0RC_0LF0RB_1LA---_0RC1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_709_18 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LD1RC_0LF0LE_1RF1LF_1RA0LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1RD1LC_0RF0RE_1LF1RF_1LA0RD_0RE---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_709_19 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LE1LD_1LE---_1RF0LB_1LF0LB_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1RE1RD_1RE---_1LF0RB_1RF0RB_1LG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_709_20 : ~halts (TM_from_str "1RB0RF_1LC0RG_1LF0RD_1LA1LE_1LB---_0LD0LC_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1RF0LD_1RA1RE_1RB---_0RD0RC_1LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_709_21 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA0LD_0LE0RF_0LC---_1LE1RC_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1LA0RD_0RE0LF_0RC---_1RE1LC_0RC0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_709_22 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA0LD_0LE0RF_0LC---_1LG1RC_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1LA0RD_0RE0LF_0RC---_1RG1LC_0RC0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_709_23 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RA0RD_1LF0LE_1LD1RB_1RA0LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1LA0LD_1RF0RE_1RD1LB_1LA0RD_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_709_24 : ~halts (TM_from_str "1RB0RF_1LC0RG_1RD0LB_0RE0LD_0RF1RB_1RA---_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LG_1LD0RB_0LE0RD_0LF1LB_1LA---_0RC1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
