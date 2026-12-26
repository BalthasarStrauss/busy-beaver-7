(* CTL7D_2024.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2024) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2024_00 : ~halts (TM_from_str "1RB1RG_0RC---_1LD1RC_1LE0RF_0LA0LD_0LB1RA_0LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1RD1LC_1RE0LF_0RA0RD_0RB1LA_0RG0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2024_01 : ~halts (TM_from_str "1RB1RG_0RC0LB_1RD---_1LE0RB_0LF1LD_0LA0RD_0LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RB_1LD---_1RE0LB_0RF1RD_0RA0LD_0RG0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2024_02 : ~halts (TM_from_str "1RB1RG_0RC0LC_1RD0LF_1RE0LC_1LF1RA_1RA1LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RC_1LD0RF_1LE0RC_1RF1LA_1LA1RC_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2024_03 : ~halts (TM_from_str "1RB1RG_0RC0LF_0RD0LG_1RE0RE_1LB1RA_0LE0LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RF_0LD0RG_1LE0LE_1RB1LA_0RE0RF_1LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2024_04 : ~halts (TM_from_str "1RB1RG_0RC0RA_1LD1RB_0LE0LD_1RF0LC_0RA---_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LA_1RD1LB_0RE0RD_1LF0RC_0LA---_1LG0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2024_05 : ~halts (TM_from_str "1RB1RG_0RC0RD_1RD0LF_0LE1RA_0LE1LF_1LC0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LD_1LD0RF_0RE1LA_0RE1RF_1RC0RC_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2024_06 : ~halts (TM_from_str "1RB1RG_0RC1LD_1LD1LF_0LE---_0RB1LC_1RA0LA_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RD_1RD1RF_0RE---_0LB1RC_1LA0RA_1RE0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2024_07 : ~halts (TM_from_str "1RB1RG_0RC1LG_1LD1RC_0RE1LG_1RG0LF_1LE---_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1RG_1RD1LC_0LE1RG_1LG0RF_1RE---_0RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2024_08 : ~halts (TM_from_str "1RB1RG_0RC1RC_1LD1RB_1LE0LF_1LF1LA_0LA0LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LC_1RD1LB_1RE0RF_1RF1RA_0RA0RE_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2024_09 : ~halts (TM_from_str "1RB1RG_0RC1RE_0LC1LD_1LE0LC_1LA0LF_1LD0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LE_0RC1RD_1RE0RC_1RA0RF_1RD0LA_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2024_10 : ~halts (TM_from_str "1RB1RG_0RC1RF_1RD0RD_1LE1LE_0LF0LE_0RA0LD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LF_1LD0LD_1RE1RE_0RF0RE_0LA0RD_0RF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2024_11 : ~halts (TM_from_str "1RB1RG_1LB1RC_1RD1LD_0RA0LE_0LF0LC_1LA0LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB1LC_1LD1RD_0LA0RE_0RF0RC_1RA0RE_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2024_12 : ~halts (TM_from_str "1RB1RG_1LB1RC_1RE0RD_1RC0LF_1LF0RA_1LD0LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB1LC_1LE0LD_1LC0RF_1RF0LA_1RD0RD_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2024_13 : ~halts (TM_from_str "1RB1RG_1LB1RC_1RG0RD_1RE1RB_0RF---_0LG1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB1LC_1LG0LD_1LE1LB_0LF---_0RG1RG_1RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2024_14 : ~halts (TM_from_str "1RB1RG_1LB1RC_1RG0RD_1RE1RB_1LF---_0LG1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB1LC_1LG0LD_1LE1LB_1RF---_0RG1RG_1RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2024_15 : ~halts (TM_from_str "1RB1RG_1LB1RC_1RG0RD_1RE1RB_1RF---_0LG1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RB1LC_1LG0LD_1LE1LB_1LF---_0RG1RG_1RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2024_16 : ~halts (TM_from_str "1RB1RG_1LC---_0LD0LC_0LE1LD_1RE0RF_1RG1RA_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_0RD0RC_0RE1RD_1LE0LF_1LG1LA_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2024_17 : ~halts (TM_from_str "1RB1RG_1LC---_0LD0LC_0RE0LA_1LF1RF_1RG1RC_0RB0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_0RD0RC_0LE0RA_1RF1LF_1LG1LC_0LB0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2024_18 : ~halts (TM_from_str "1RB1RG_1LC---_0LD0LC_1RE0RF_1RD0RA_1LC0LA_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_0RD0RC_1LE0LF_1LD0LA_1RC0RA_1LF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2024_19 : ~halts (TM_from_str "1RB1RG_1LC---_0LD0RD_1RF0LE_1LD1LE_0RA1LA_1RC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_0RD0LD_1LF0RE_1RD1RE_0LA1RA_1LC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2024_20 : ~halts (TM_from_str "1RB1RG_1LC---_0LD1LC_1RE1LD_0RF0LC_1RA0LD_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_0RD1RC_1LE1RD_0LF0RC_1LA0RD_1RD0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2024_21 : ~halts (TM_from_str "1RB1RG_1LC---_0LF0RD_1LE1RD_1LF0LC_1RA0LE_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_0RF0LD_1RE1LD_1RF0RC_1LA0RE_0LA1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2024_22 : ~halts (TM_from_str "1RB1RG_1LC---_0LF1LD_1RE0LD_0RE1LF_0LC1RA_1LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_0RF1RD_1LE0RD_0LE1RF_0RC1LA_1RG0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2024_23 : ~halts (TM_from_str "1RB1RG_1LC---_0LF1RD_0RA1LE_1RE0LC_0LG0RA_0LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_0RF1LD_0LA1RE_1LE0RC_0RG0LA_0RE0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2024_24 : ~halts (TM_from_str "1RB1RG_1LC---_0RA0LD_1RE1LD_1RE0LF_1LC1LF_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_0LA0RD_1LE1RD_1LE0RF_1RC1RF_0LC1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
