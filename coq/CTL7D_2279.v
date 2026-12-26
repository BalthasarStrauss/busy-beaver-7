(* CTL7D_2279.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2279) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2279_00 : ~halts (TM_from_str "1RB0LC_1LC0LE_0LD0LC_0RE1LF_1RE0RA_1LG0LB_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RE_0RD0RC_0LE1RF_1LE0LA_1RG0RB_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2279_01 : ~halts (TM_from_str "1RB0LC_1LC0LF_1LD1LB_1LE1LG_1RF1RB_1LD0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RF_1RD1RB_1RE1RG_1LF1LB_1RD0LE_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2279_02 : ~halts (TM_from_str "1RB0LC_1LC0RA_1LA1LD_1LE1RE_1RF1LB_1RG0LD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1RA1RD_1RE1LE_1LF1RB_1LG0RD_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2279_03 : ~halts (TM_from_str "1RB0LC_1LC0RA_1RA0LD_0RC1LE_0LF1LG_0RA0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_1LA0RD_0LC1RE_0RF1RG_0LA0RE_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2279_04 : ~halts (TM_from_str "1RB0LC_1LC0RD_1RD0LB_0RA1LE_0LF0LF_1RE1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1LD0RB_0LA1RE_0RF0RF_1LE1RG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2279_05 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LD0LD_1LE1LC_1RE1LB_---1RG_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RD0RD_1RE1RC_1LE1RB_---1LG_1LA1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2279_06 : ~halts (TM_from_str "1RB0LC_1LC0RF_1LG0LD_0LE1LA_1LA---_0RB1LA_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1RG0RD_0RE1RA_1RA---_0LB1RA_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2279_07 : ~halts (TM_from_str "1RB0LC_1LC0RF_1RB1LD_1RE1LA_---0LF_0RD0LG_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_1LB1RD_1LE1RA_---0RF_0LD0RG_1LC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2279_08 : ~halts (TM_from_str "1RB0LC_1LC1LB_---0RD_1RF1LE_0LD1RB_1RA0RG_0LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RB_---0LD_1LF1RE_0RD1LB_1LA0LG_0RB0RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2279_09 : ~halts (TM_from_str "1RB0LC_1LC1LB_1RB0LD_0RE0LA_1RF1RE_0RG1RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RB_1LB0RD_0LE0RA_1LF1LE_0LG1LD_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2279_10 : ~halts (TM_from_str "1RB0LC_1LC1RB_1LD1LA_1LE1LC_1RF0RB_---0RG_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1RD1RA_1RE1RC_1LF0LB_---0LG_1LG0LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2279_11 : ~halts (TM_from_str "1RB0LC_1LC1RD_1RD1LA_0RF0RE_0LF---_0LA1RG_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LD_1LD1RA_0LF0LE_0RF---_0RA1LG_0RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2279_12 : ~halts (TM_from_str "1RB0LC_1LC1RE_1LF0LD_0RE0LB_0RC1RA_1LA1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LE_1RF0RD_0LE0RB_0LC1LA_1RA1RG_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2279_13 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LA0LD_1LE---_1RB1LG_0RE0RA_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1RA0RD_1RE---_1LB1RG_0LE0LA_0RF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2279_14 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LD0RG_1RC0LE_1RF0LD_1RA1RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RF_1RD0LG_1LC0RE_1LF0RD_1LA1LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2279_15 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD1LD_1LA1LD_1RG1RF_1RC0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_0RD1RD_1RA1RD_1LG1LF_1LC0LA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2279_16 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0LG_1LA1LD_0RF1LA_0LA1LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0RG_1RA1RD_0LF1RA_0RA1RB_---1RB") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2279_17 : ~halts (TM_from_str "1RB0LC_1RC0RG_1LD1LA_1RE0LA_0RA0RF_1RD0RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LG_1RD1RA_1LE0RA_0LA0LF_1LD0LD_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2279_18 : ~halts (TM_from_str "1RB0LC_1RC1LB_1RD1RC_1LE0RD_1LF0LA_1LG---_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RB_1LD1LC_1RE0LD_1RF0RA_1RG---_0RE0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2279_19 : ~halts (TM_from_str "1RB0LC_1RC1RD_1LA1LC_0RB1RE_0RB1RF_0RG1RD_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LD_1RA1RC_0LB1LE_0LB1LF_0LG1LD_---0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2279_20 : ~halts (TM_from_str "1RB0LD_0LB1RC_1RD1RG_1LE0RA_0LF1LD_1RA0LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RB1LC_1LD1LG_1RE0LA_0RF1RD_1LA0RF_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2279_21 : ~halts (TM_from_str "1RB0LD_0LC---_1RG1LD_1RE0LE_0RF1LA_1LC1RE_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC---_1LG1RD_1LE0RE_0LF1RA_1RC1LE_0LC1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2279_22 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LD1RC_1LF1LE_1RC1LA_1LA1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LE_1RD1LC_1RF1RE_1LC1RA_1RA1RG_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2279_23 : ~halts (TM_from_str "1RB0LD_0LC0RF_1RA1LC_0LF0LE_0RD1LA_1RC1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0RC0LF_1LA1RC_0RF0RE_0LD1RA_1LC1LG_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2279_24 : ~halts (TM_from_str "1RB0LD_0RC0LB_1RD1LE_1LB1LD_0RF0RG_---1RE_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC0RB_1LD1RE_1RB1RD_0LF0LG_---1LE_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
