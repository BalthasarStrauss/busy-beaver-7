(* CTL7D_1201.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1201) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1201_00 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1RB_1LE0RA_0LF1LF_0LA0RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD1LB_1RE0LA_0RF1RF_0RA0LD_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1201_01 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1RB_1RE---_0RG1LF_0LA1LE_0LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD1LB_1LE---_0LG1RF_0RA1RE_0RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1201_02 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1RB_1RE0RF_0LA1LF_0LD1LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD1LB_1LE0LF_0RA1RF_0RD1RE_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1201_03 : ~halts (TM_from_str "1RB0LB_0RC1RD_1LA1LF_1LE0RA_---1LC_0RF0LG_1LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LD_1RA1RF_1RE0LA_---1RC_0LF0RG_1RC0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1201_04 : ~halts (TM_from_str "1RB0LB_1LC0LA_1RD1RC_1LA0RE_1RF0RG_1LC1RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RA_1LD1LC_1RA0LE_1LF0LG_1RC1LD_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1201_05 : ~halts (TM_from_str "1RB0LB_1LC0LE_---0RD_1RF1LE_0LD1LB_1RG0RA_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RE_---0LD_1LF1RE_0RD1RB_1LG0LA_1LB0RC") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1201_06 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RG1RA_1RE---_0RF0LF_0RC0LE_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LD_1LG1LA_1LE---_0LF0RF_0LC0RE_1RA0RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1201_07 : ~halts (TM_from_str "1RB0LB_1LC0RE_0LD1LB_1RA1LF_1RF0LB_1LB0LG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_0RD1RB_1LA1RF_1LF0RB_1RB0RG_---1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1201_08 : ~halts (TM_from_str "1RB0LB_1LC0RE_1RE0LD_1LA1LF_0RA0RC_0LC0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1LE0RD_1RA1RF_0LA0LC_0RC0RG_0LE---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1201_09 : ~halts (TM_from_str "1RB0LB_1LC1LA_0RE1RD_---0LA_1LF1RF_1RG1RC_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_0LE1LD_---0RA_1RF1LF_1LG1LC_1RG0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1201_10 : ~halts (TM_from_str "1RB0LB_1LC1LA_0RF0RD_0RG1RE_1LB1RC_---1RG_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_0LF0LD_0LG1LE_1RB1LC_---1LG_1RG1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1201_11 : ~halts (TM_from_str "1RB0LB_1LC1RB_0LE0LD_1LB0LC_1RE1RF_0RA1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LB_0RE0RD_1RB0RC_1LE1LF_0LA1LG_0LB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1201_12 : ~halts (TM_from_str "1RB0LB_1LC1RG_1RE1LD_0LE1LC_0RF1RB_1RA---_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LG_1LE1RD_0RE1RC_0LF1LB_1LA---_1LE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1201_13 : ~halts (TM_from_str "1RB0LB_1RC0LA_1RD0RF_1LE0RB_---1LB_1RG1RA_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1LD0LF_1RE0LB_---1RB_1LG1LA_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1201_14 : ~halts (TM_from_str "1RB0LB_1RC0LA_1RD0RF_1LE0RB_---1LB_1RG1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1LD0LF_1RE0LB_---1RB_1LG1LA_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1201_15 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LA0RE_1RA1LF_0LD0LG_0LE1LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RD_1RA0LE_1LA1RF_0RD0RG_0RE1RB_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1201_16 : ~halts (TM_from_str "1RB0LB_1RC0RF_0LD---_1RF0LE_1LA1LE_0RA1RG_1RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LF_0RD---_1LF0RE_1RA1RE_0LA1LG_1LD0RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1201_17 : ~halts (TM_from_str "1RB0LB_1RC1LA_0RD0RC_1LA0LE_1LE1LF_0LG---_0RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RA_0LD0LC_1RA0RE_1RE1RF_0RG---_0LB1LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1201_18 : ~halts (TM_from_str "1RB0LB_1RC1LB_1LA1RD_0RE1RF_0RB1LB_1RA0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1RA1LD_0LE1LF_0LB1RB_1LA0RG_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1201_19 : ~halts (TM_from_str "1RB0LB_1RC1RA_1LD0RF_1LA0LE_---0LC_1RB0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LA_1RD0LF_1RA0RE_---0RC_1LB0RG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1201_20 : ~halts (TM_from_str "1RB0LB_1RC1RB_1LD0RG_1RF0LE_1RB0LD_1RB---_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LB_1RD0LG_1LF0RE_1LB0RD_1LB---_1LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1201_21 : ~halts (TM_from_str "1RB0LB_1RC1RE_1LD0LA_0RB1LC_1RF0RB_0RA0RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LE_1RD0RA_0LB1RC_1LF0LB_0LA0LG_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1201_22 : ~halts (TM_from_str "1RB0LB_1RC1RE_1RD1LF_1LE1LC_0RG0RD_1LE0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LE_1LD1RF_1RE1RC_0LG0LD_1RE0RD_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1201_23 : ~halts (TM_from_str "1RB0LB_1RC1RG_0RD1LE_1LE1LA_0LF---_0RA1LD_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LG_0LD1RE_1RE1RA_0RF---_0LA1RD_1RF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1201_24 : ~halts (TM_from_str "1RB0LC_0LA0RD_1LD0LE_1RE1LD_1RF1LC_1RG---_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RA0LD_1RD0RE_1LE1RD_1LF1RC_1LG---_1LA0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
