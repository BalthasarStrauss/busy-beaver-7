(* CTL7D_041.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 41) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_041_00 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RA1LD_0RE0LF_1RC0RF_0LA0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1LA1RD_0LE0RF_1LC0LF_0RA0LG_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_041_01 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RA1LF_0RE---_0RF0RG_0LG1RA_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1LA1RF_0LE---_0LF0LG_0RG1LA_1RE0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_041_02 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD---_1LE1LD_1LA1LG_1LB0RG_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD---_1RE1RD_1RA1RG_1RB0LG_0LA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_041_03 : ~halts (TM_from_str "1RB0LC_1LA1RF_1LD1RE_0LE1LC_1LA0RC_0RG1RB_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1RD1LE_0RE1RC_1RA0LC_0LG1LB_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_041_04 : ~halts (TM_from_str "1RB0LC_1LA1RF_1RD1LE_1RA1LD_0RB0LD_0RG---_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_1LD1RE_1LA1RD_0LB0RD_0LG---_0RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_041_05 : ~halts (TM_from_str "1RB0LC_1LA1RG_0LD0LB_0LE0LC_1RF---_1RA0RB_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_0RD0RB_0RE0RC_1LF---_1LA0LB_0LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_041_06 : ~halts (TM_from_str "1RB0LC_1LA1RG_1LD1RB_0RE0LE_0LC0RF_1RG---_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_1RD1LB_0LE0RE_0RC0LF_1LG---_1LD0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_041_07 : ~halts (TM_from_str "1RB0LC_1LA1RG_1RD0LA_0RE1LC_1RE1RF_1RB---_1RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LG_1LD0RA_0LE1RC_1LE1LF_1LB---_1LG0RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_041_08 : ~halts (TM_from_str "1RB0LC_1LB1LA_1RD1LG_0RE1RE_1LF0RD_0LB0LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1RA_1LD1RG_0LE1LE_1RF0LD_0RB0RE_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_041_09 : ~halts (TM_from_str "1RB0LC_1LB1LA_1RD1LG_0RE1RE_1LF0RD_0LB0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RB1RA_1LD1RG_0LE1LE_1RF0LD_0RB0RE_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_041_10 : ~halts (TM_from_str "1RB0LC_1LC---_1LD0LD_1RE1LC_0RF1RG_1LB1RD_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_1RD0RD_1LE1RC_0LF1LG_1RB1LD_0LA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_041_11 : ~halts (TM_from_str "1RB0LC_1LC---_1RB1LD_1LE0LA_0LF1LB_1RF0RG_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_1LB1RD_1RE0RA_0RF1RB_1LF0LG_1LA1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_041_12 : ~halts (TM_from_str "1RB0LC_1LC---_1RD1LC_0RA1RE_1LA0RF_0LG1RC_0LG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_1LD1RC_0LA1LE_1RA0LF_0RG1LC_0RG0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_041_13 : ~halts (TM_from_str "1RB0LC_1LC---_1RD1LC_0RA1RE_1LA0RF_0LG1RC_0LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_1LD1RC_0LA1LE_1RA0LF_0RG1LC_0RG1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_041_14 : ~halts (TM_from_str "1RB0LC_1LC---_1RF0LD_1LE1LG_1LF1RE_1RG0LA_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC---_1LF0RD_1RE1RG_1RF1LE_1LG0RA_0LA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_041_15 : ~halts (TM_from_str "1RB0LC_1LC0LD_1RA1RD_0LE1LB_0LC1RF_0LF1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RD_1LA1LD_0RE1RB_0RC1LF_0RF1LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_041_16 : ~halts (TM_from_str "1RB0LC_1LC0LD_1RA1RD_0LE1LB_0LC1RF_0RE0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RD_1LA1LD_0RE1RB_0RC1LF_0LE0LG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_041_17 : ~halts (TM_from_str "1RB0LC_1LC0LD_1RA1RD_0LE1LB_0LC1RF_0RE1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RD_1LA1LD_0RE1RB_0RC1LF_0LE1LG_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_041_18 : ~halts (TM_from_str "1RB0LC_1LC0LD_1RA1RD_0LE1LB_0LC1RF_0RE1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RD_1LA1LD_0RE1RB_0RC1LF_0LE1LG_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_041_19 : ~halts (TM_from_str "1RB0LC_1LC0LD_1RA1RD_0LE1LB_0LC1RF_0RG---_0LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RD_1LA1LD_0RE1RB_0RC1LF_0LG---_0RC1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_041_20 : ~halts (TM_from_str "1RB0LC_1LC0RA_0RE0LD_0LE---_0RF0LG_1LA1RE_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_0LE0RD_0RE---_0LF0RG_1RA1LE_1RE1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_041_21 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LD0LB_0RE1LB_---0RF_0LA1RG_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1RD0RB_0LE1RB_---0LF_0RA1LG_0LF1LE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_041_22 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LE1LD_1LB1RG_1LF1RB_0RD0LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1RE1RD_1RB1LG_1RF1LB_0LD0RF_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_041_23 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA0LB_1RE0RA_1RF0RD_0LG0LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA0RB_1LE0LA_1LF0LD_0RG0RF_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_041_24 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LA0LB_1RE0RA_1RF0RD_1LG0LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RA0RB_1LE0LA_1LF0LD_1RG0RF_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
