(* CTL7D_2201.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2201) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2201_00 : ~halts (TM_from_str "1RB1RG_1LC0RE_1LD0LB_1LE1RA_1RF1LA_---1RD_0LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1RD0RB_1RE1LA_1LF1RA_---1LD_0RF1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2201_01 : ~halts (TM_from_str "1RB1RG_1LC0RE_1RD0LD_1RA0LC_0RF0RF_0LC0LD_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LE_1LD0RD_1LA0RC_0LF0LF_0RC0RD_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2201_02 : ~halts (TM_from_str "1RB1RG_1LC0RF_1LF0LD_1LE0LG_0LC0RD_1RA---_0RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LF_1RF0RD_1RE0RG_0RC0LD_1LA---_0LA0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2201_03 : ~halts (TM_from_str "1RB1RG_1LC1LA_0RD0LB_1RA1RE_0RF0LC_---1LG_1LB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RA_0LD0RB_1LA1LE_0LF0RC_---1RG_1RB0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2201_04 : ~halts (TM_from_str "1RB1RG_1LC1LB_1RA1RD_---1RE_1LF1RA_0LB0LF_0RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1RB_1LA1LD_---1LE_1RF1LA_0RB0RF_0LC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2201_05 : ~halts (TM_from_str "1RB1RG_1LC1RA_0LD0LC_1LE1LD_1LF0RA_1RB---_0RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_0RD0RC_1RE1RD_1RF0LA_1LB---_0LB0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2201_06 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RD0LC_1LE0RF_0LB0LE_1LG1RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1LD0RC_1RE0LF_0RB0RE_1RG1LA_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2201_07 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RE0LD_0LB0LC_1RF0RB_1LD---_1RC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1LE0RD_0RB0RC_1LF0LB_1RD---_1LC0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2201_08 : ~halts (TM_from_str "1RB1RG_1LC1RA_1RG0LD_1RE0LD_1LF---_0LB0LF_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC1LA_1LG0RD_1LE0RD_1RF---_0RB0RF_1LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2201_09 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RD_0LE1LC_1RF0LD_0RE1RA_0LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD0LD_0RE1RC_1LF0RD_0LE1LA_0RE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2201_10 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RE_0LF0LC_1LC1RA_1RB0RE_1LC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD0LE_0RF0RC_1RC1LA_1LB0LE_1RC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2201_11 : ~halts (TM_from_str "1RB1RG_1RC---_1LD0RF_0LA1LE_0LC1LD_0RA0LD_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC---_1RD0LF_0RA1RE_0RC1RD_0LA0RD_1LF1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2201_12 : ~halts (TM_from_str "1RB1RG_1RC0LE_0RD1RA_1LD0LE_1LB0LF_1LE1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_0LD1LA_1RD0RE_1RB0RF_1RE1RE_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2201_13 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0LD_1LE0RF_1RB0LB_1RA---_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0RE_1LD0RD_1RE0LF_1LB0RB_1LA---_0LB1LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2201_14 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD1LE_1RA0LE_1LC0LF_0LD0LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LD_1RD1RE_1LA0RE_1RC0RF_0RD0RB_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2201_15 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD1LG_1RA0LE_1LC0LF_0LD0LB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LD_1RD1RG_1LA0RE_1RC0RF_0RD0RB_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2201_16 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD1RC_1RF0LE_1LB0LC_0RA1RF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LD_1RD1LC_1LF0RE_1RB0RC_0LA1LF_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2201_17 : ~halts (TM_from_str "1RB1RG_1RC0RD_1LD1RF_1RA0LE_1LB1LE_1RB1RF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LD_1RD1LF_1LA0RE_1RB1RE_1LB1LF_---0RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2201_18 : ~halts (TM_from_str "1RB1RG_1RC0RE_0LD0RA_1LA1LD_---0RF_0LA1LB_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_0RD0LA_1RA1RD_---0LF_0RA1RB_1LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2201_19 : ~halts (TM_from_str "1RB1RG_1RC0RE_0LD0RA_1LA1LD_---0RF_0LG1LB_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_0RD0LA_1RA1RD_---0LF_0RG1RB_1LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2201_20 : ~halts (TM_from_str "1RB1RG_1RC0RE_0LD0RA_1LA1LD_---0RF_0RG1LB_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_0RD0LA_1RA1RD_---0LF_0LG1RB_1LB0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2201_21 : ~halts (TM_from_str "1RB1RG_1RC0RE_0LD0RA_1LA1LD_---0RF_1LC1LB_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_0RD0LA_1RA1RD_---0LF_1RC1RB_1LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2201_22 : ~halts (TM_from_str "1RB1RG_1RC0RE_0LD0RA_1LA1LD_---1RF_0LA0RA_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_0RD0LA_1RA1RD_---1LF_0RA0LA_1LB0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2201_23 : ~halts (TM_from_str "1RB1RG_1RC0RE_0LD0RA_1LA1LD_---1RF_1RB0RA_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_0RD0LA_1RA1RD_---1LF_1LB0LA_1LB0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2201_24 : ~halts (TM_from_str "1RB1RG_1RC0RE_0LD0RA_1LA1LD_---1RF_1RC0RA_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1LC0LE_0RD0LA_1RA1RD_---1LF_1LC0LA_1LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
