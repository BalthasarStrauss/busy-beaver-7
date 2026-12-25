(* CTL7D_119.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 119) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_119_00 : ~halts (TM_from_str "1RB0RG_1RC1RG_0LD---_1RF1LE_1LF0LD_0RG0LD_1RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LG_0RD---_1LF1RE_1RF0RD_0LG0RD_1LE1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_01 : ~halts (TM_from_str "1RB0RG_1RC1RG_1LD0LE_---1LE_1RC0LF_1LG1LC_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LG_1RD0RE_---1RE_1LC0RF_1RG1RC_1LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_02 : ~halts (TM_from_str "1RB1LA_0LA1RC_0RD0RD_1RE1LF_0RF1RB_1LD0RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_0LD0LD_1LE1RF_0LF1LB_1RD0LG_---0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_03 : ~halts (TM_from_str "1RB1LA_0LA1RC_1RA0RD_0RG0RE_0LF0RF_1LE0LA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RA1LC_1LA0LD_0LG0LE_0RF0LF_1RE0RA_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_119_04 : ~halts (TM_from_str "1RB1LA_0LC0LB_1RC0RD_1LE1RD_0LF1RC_1LG0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0RB_1LC0LD_1RE1LD_0RF1LC_1RG0RA_0LA---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_119_05 : ~halts (TM_from_str "1RB1LA_0LC0LB_1RC0RD_1LE1RD_0LF1RC_1LG0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC0RB_1LC0LD_1RE1LD_0RF1LC_1RG0RA_1LB---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_06 : ~halts (TM_from_str "1RB1LA_0LC1LB_0RC1LD_1RE0LA_1RF0RD_1RG1RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RB_0LC1RD_1LE0RA_1LF0LD_1LG1LE_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_07 : ~halts (TM_from_str "1RB1LA_0LC1LB_0RD1LD_1RE0LA_1RF0RD_1RG1RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RB_0LD1RD_1LE0RA_1LF0LD_1LG1LE_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_08 : ~halts (TM_from_str "1RB1LA_0LC1LB_0RE1LD_1RE0LA_1RF0RD_1RG1RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1RB_0LE1RD_1LE0RA_1LF0LD_1LG1LE_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_119_09 : ~halts (TM_from_str "1RB1LA_0LC1RF_1RE0LD_1LB0RD_1RA---_0RG1RB_0RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RC1LF_1LE0RD_1RB0LD_1LA---_0LG1LB_0LC1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_10 : ~halts (TM_from_str "1RB1LA_0RC0LB_0LD1RC_1RE0LG_1RF---_1LD0RG_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RB_0RD1LC_1LE0RG_1LF---_1RD0LG_1RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_11 : ~halts (TM_from_str "1RB1LA_0RC0LB_1RD---_1LE0RF_1RD1LE_0LA1RG_1RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RB_1LD---_1RE0LF_1LD1RE_0RA1LG_1LD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_12 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD0LA_0LE1RF_0LA1LE_0RG1RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1LD0RA_0RE1LF_0RA1RE_0LG1LC_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_13 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD0RF_1LD0LE_1LE0LA_0RG0RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1LD0LF_1RD0RE_1RE0RA_0LG0LA_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_14 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD1RA_0RE1RG_1LF1RF_0LB0RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1LD1LA_0LE1LG_1RF1LF_0RB0LE_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_15 : ~halts (TM_from_str "1RB1LA_0RC0LE_1RD1RA_1RE0LB_1LF1RG_1LE0LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RE_1LD1LA_1LE0RB_1RF1LG_1RE0RA_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_16 : ~halts (TM_from_str "1RB1LA_0RC0LF_0LD0RB_1RE0LA_1RC---_0LG1LC_0RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0RF_0RD0LB_1LE0RA_1LC---_0RG1RC_0LG1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_17 : ~halts (TM_from_str "1RB1LA_0RC0RD_0LD1LA_1RE0LC_1RF0RG_1LD---_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LD_0RD1RA_1LE0RC_1LF0LG_1RD---_1LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_18 : ~halts (TM_from_str "1RB1LA_0RC0RE_1LD0LC_1RA1RF_1RG1RD_1LC0LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LE_1RD0RC_1LA1LF_1LG1LD_1RC0RA_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_19 : ~halts (TM_from_str "1RB1LA_0RC0RF_0RD0RG_0RE---_1LF1LG_0LF0LG_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LF_0LD0LG_0LE---_1RF1RG_0RF0RG_1LA0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_20 : ~halts (TM_from_str "1RB1LA_0RC0RF_0RD1RA_0RE0LG_1LF---_1LF0LA_0LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LF_0LD1LA_0LE0RG_1RF---_1RF0RA_0RG1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_21 : ~halts (TM_from_str "1RB1LA_0RC0RF_1LD0RG_0LD0LE_1LF0LA_1RA1RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LF_1RD0LG_0RD0RE_1RF0RA_1LA1LE_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_22 : ~halts (TM_from_str "1RB1LA_0RC0RF_1RD---_1RE0RA_1LF0LG_1RE0LE_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LF_1LD---_1LE0LA_1RF0RG_1LE0RE_1RE0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_23 : ~halts (TM_from_str "1RB1LA_0RC0RF_1RD1RA_1RE0LE_1LF0LG_1LF0LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LF_1LD1LA_1LE0RE_1RF0RG_1RF0RA_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_119_24 : ~halts (TM_from_str "1RB1LA_0RC0RF_1RD1RA_1RE0LE_1LF0LG_1LG0LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC0LF_1LD1LA_1LE0RE_1RF0RG_1RG0RA_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
