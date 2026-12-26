(* CTL7D_2119.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2119) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2119_00 : ~halts (TM_from_str "1RB0RD_1LC0RF_1RA0LB_0LE0RG_0RC0LC_1LD---_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0LF_1LA0RB_0RE0LG_0LC0RC_1RD---_1RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2119_01 : ~halts (TM_from_str "1RB0RD_1LC1LD_0RA1LB_1RF0LE_1RC1LG_1RB0LC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RD_0LA1RB_1LF0RE_1LC1RG_1LB0RC_1RC---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2119_02 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RA1RG_1RF1LB_---1LE_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_1LA0RB_1LA1LG_1LF1RB_---1RE_1LF1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2119_03 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RD1LB_0RG1RA_0LF0RF_0RD0LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_1LD1RB_0LG1LA_0RF0LF_0LD0RB_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2119_04 : ~halts (TM_from_str "1RB0RD_1LC1LF_1LA1RA_1RE0LE_0RB1LG_0RF1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RF_1RA1LA_1LE0RE_0LB1RG_0LF1LE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2119_05 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_0RF0LF_1RG0RC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RD_1LA0RC_0LF0RF_1LG0LC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2119_06 : ~halts (TM_from_str "1RB0RD_1LC1RG_1RE0LD_1LC0LB_0RF0RC_1RA0RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_1LE0RD_1RC0RB_0LF0LC_1LA0LA_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2119_07 : ~halts (TM_from_str "1RB0RD_1RC0LA_1LB0RF_1LE1RG_0LB0LA_0RD0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RA_1RB0LF_1RE1LG_0RB0RA_0LD0LE_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2119_08 : ~halts (TM_from_str "1RB0RD_1RC0LA_1RD1RA_1LE1RA_0LF0LA_1LG0LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RA_1LD1LA_1RE1LA_0RF0RA_1RG0RE_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2119_09 : ~halts (TM_from_str "1RB0RD_1RC0LC_1RD0LB_1LC0RE_1RF---_1RG1RA_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RC_1LD0RB_1RC0LE_1LF---_1LG1LA_1LA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2119_10 : ~halts (TM_from_str "1RB0RD_1RC0LG_0LA0RC_0RE---_1RF1RA_1LB0RF_0LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RG_0RA0LC_0LE---_1LF1LA_1RB0LF_0RF0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2119_11 : ~halts (TM_from_str "1RB0RD_1RC0RG_0LD0LC_1RE1LD_1RF0LC_0RG---_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_0RD0RC_1LE1RD_1LF0RC_0LG---_1LA0RE") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2119_12 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LA0LF_0RF1LE_0LC---_1LC0LD_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1RA0RF_0LF1RE_0RC---_1RC0RD_1LA0LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2119_13 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD0LA_1LE1LD_1RF0LC_0LG0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD0RA_1RE1RD_1LF0RC_0RG0LA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2119_14 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD0LD_1RA1LE_0LA0LF_1RD0LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD0RD_1LA1RE_0RA0RF_1LD0RE_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2119_15 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD0RF_1RA0LE_1LD0LD_0LD0RC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD0LF_1LA0RE_1RD0RD_0RD0LC_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2119_16 : ~halts (TM_from_str "1RB0RD_1RC1LB_1LA1LF_1LA1RE_0RD1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RB_1RA1RF_1RA1LE_0LD1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2119_17 : ~halts (TM_from_str "1RB0RD_1RC1LB_1RD0RE_1LE0LE_1RF0LD_1RG0RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RB_1LD0LE_1RE0RE_1LF0RD_1LG0LA_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2119_18 : ~halts (TM_from_str "1RB0RD_1RC1RA_1LD1LG_---1RE_0RG0LF_1RG1LF_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LA_1RD1RG_---1LE_0LG0RF_1LG1RF_1LB0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2119_19 : ~halts (TM_from_str "1RB0RD_1RC1RE_1LD1RA_1RG1LB_1LF0LE_1LB1LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LE_1RD1LA_1LG1RB_1RF0RE_1RB1RF_1LA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2119_20 : ~halts (TM_from_str "1RB0RD_1RC1RF_1LA0LE_---1LE_0LC0RA_1RG0RF_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_1RA0RE_---1RE_0RC0LA_1LG0LF_1LA1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2119_21 : ~halts (TM_from_str "1RB0RD_1RC1RG_1RD0RA_1LE0LD_1RC1LF_0RG0LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_1LD0LA_1RE0RD_1LC1RF_0LG0RD_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2119_22 : ~halts (TM_from_str "1RB0RE_0LC0RF_---1LD_1RD1LE_1LG1LA_1RC1RA_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_---1RD_1LD1RE_1RG1RA_1LC1LA_0LF0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2119_23 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RC_1RA0LB_0RA1RG_0RD0LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LC_1LA0RB_0LA1LG_0LD0RB_0RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2119_24 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RC_1RA0LB_0RA1RG_0RD0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LC_1LA0RB_0LA1LG_0LD0RD_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
