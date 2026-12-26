(* CTL7D_2262.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2262) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2262_00 : ~halts (TM_from_str "1RB1RA_1LC1RG_1RE0LD_1LC0LC_1LA0RF_1LG1RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LG_1LE0RD_1RC0RC_1RA0LF_1RG1LE_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2262_01 : ~halts (TM_from_str "1RB1RA_1RC0LE_1RD1RG_1LE0RB_1LA0LF_1RB1LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_1LD1LG_1RE0LB_1RA0RF_1LB1RE_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2262_02 : ~halts (TM_from_str "1RB1RA_1RC0LE_1RD1RG_1LE0RF_1LF0LB_0RD0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_1LD1LG_1RE0LF_1RF0RB_0LD0RA_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2262_03 : ~halts (TM_from_str "1RB1RA_1RC0LF_1LD0LA_0LE0LD_1LA1LC_1RB1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RF_1RD0RA_0RE0RD_1RA1RC_1LB1LG_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2262_04 : ~halts (TM_from_str "1RB1RA_1RC0LG_1RD0LA_0LE0RC_1LF1LE_0LB1LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RG_1LD0RA_0RE0LC_1RF1RE_0RB1RC_---0RD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2262_05 : ~halts (TM_from_str "1RB1RA_1RC0RF_1LD1LC_---1LE_1LA0LE_1LA1RG_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LF_1RD1RC_---1RE_1RA0RE_1RA1LG_0LB1LF") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2262_06 : ~halts (TM_from_str "1RB1RA_1RC0RG_0LD0RF_1LE1LE_1LF0LD_1RA0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_0RD0LF_1RE1RE_1RF0RD_1LA0RE_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2262_07 : ~halts (TM_from_str "1RB1RA_1RC0RG_1RD1LA_1LE1RA_0RC0LF_0LD0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_1LD1RA_1RE1LA_0LC0RF_0RD0RE_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2262_08 : ~halts (TM_from_str "1RB1RA_1RC1LG_1LD0RE_1RE0LD_0RF---_1RA0LD_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RG_1RD0LE_1LE0RD_0LF---_1LA0RD_0RB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2262_09 : ~halts (TM_from_str "1RB1RA_1RC1RB_1RD0LF_1RE0RG_1LF0RA_1LC0LC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1LB_1LD0RF_1LE0LG_1RF0LA_1RC0RC_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2262_10 : ~halts (TM_from_str "1RB1RB_0RC1RD_1LD---_1LE0RA_1RG0LF_0LE0LA_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LD_1RD---_1RE0LA_1LG0RF_0RE0RA_0LE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2262_11 : ~halts (TM_from_str "1RB1RB_0RC1RF_1LD1RG_1LE0LE_1RB0LD_0LF0RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1LF_1RD1LG_1RE0RE_1LB0RD_0RF0LA_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2262_12 : ~halts (TM_from_str "1RB1RB_1LC0RA_1LD1LC_0RE1LF_0RA1RE_0LC0LG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_1RD1RC_0LE1RF_0LA1LE_0RC0RG_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2262_13 : ~halts (TM_from_str "1RB1RB_1LC1LE_0RD0LB_1RA1RE_1RF1LC_---0RG_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1RE_0LD0RB_1LA1LE_1LF1RC_---0LG_1RB0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2262_14 : ~halts (TM_from_str "1RB1RB_1LC1RE_---1LD_1LE0LG_1RA1LF_0LC0RA_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LE_---1RD_1RE0RG_1LA1RF_0RC0LA_1LB1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2262_15 : ~halts (TM_from_str "1RB1RB_1LC1RF_1LE0LD_1LC0LG_0RA0RB_0RB1RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LF_1RE0RD_1RC0RG_0LA0LB_0LB1LE_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2262_16 : ~halts (TM_from_str "1RB1RB_1RC0LE_1LD1RG_---0RB_1LF1LC_1RC1LE_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0RE_1RD1LG_---0LB_1RF1RC_1LC1RE_0LA0RD") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2262_17 : ~halts (TM_from_str "1RB1RB_1RC0RD_1LD0RF_1RG1LE_1RB0LE_---1RE_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC0LD_1RD0LF_1LG1RE_1LB0RE_---1LE_0LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2262_18 : ~halts (TM_from_str "1RB1RB_1RC1LG_1LD0RD_1RF0LE_1RC1LE_---0RB_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1RG_1RD0LD_1LF0RE_1LC1RE_---0LB_1LA1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2262_19 : ~halts (TM_from_str "1RB1RC_0LA0LF_1RD---_1LE1RA_1RF1LF_1RG0LE_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0RF_1LD---_1RE1LA_1LF1RF_1LG0RE_0LA0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2262_20 : ~halts (TM_from_str "1RB1RC_0LA1LC_1LD0LE_---0LE_1LF0LB_1RG1LF_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA1RC_1RD0RE_---0RE_1RF0RB_1LG1RF_1RB0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2262_21 : ~halts (TM_from_str "1RB1RC_0LC---_0RA1RD_1LE0RA_1RC1LF_0LE0LG_1RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_0LA1LD_1RE0LA_1LC1RF_0RE0RG_1LB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2262_22 : ~halts (TM_from_str "1RB1RC_0LC---_1LC0RD_1LE1RA_0RE1LF_1LG0LG_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_1RC0LD_1RE1LA_0LE1RF_1RG0RG_1LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2262_23 : ~halts (TM_from_str "1RB1RC_0LC1LA_1RD1LC_0RG1LE_---0LF_1RD0LD_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1RA_1LD1RC_0LG1RE_---0RF_1LD0RD_1RA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2262_24 : ~halts (TM_from_str "1RB1RC_0LC1LF_1LE0RD_1LB0RA_1LF0LB_0RG1RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC1RF_1RE0LD_1RB0LA_1RF0RB_0LG1LA_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
