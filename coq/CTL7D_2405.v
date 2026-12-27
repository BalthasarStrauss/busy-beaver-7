(* CTL7D_2405.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2405) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2405_00 : ~halts (TM_from_str "1RB0LF_0LC1LG_0RD1LD_1RE0LD_0LF0RC_---1LA_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1RG_0LD1RD_1LE0RD_0RF0LC_---1RA_1RA1RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2405_01 : ~halts (TM_from_str "1RB0LF_0RC---_1LC1LD_1RE0LG_0RD1RF_0RB0RA_0LD1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_1RC1RD_1LE0RG_0LD1LF_0LB0LA_0RD1RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2405_02 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD0RD_1RE0RF_1LF1RG_1LA0LF_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD0LD_1LE0LF_1RF1LG_1RA0RF_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2405_03 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD0RD_1RE0RG_1LA1RF_1LA0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD0LD_1LE0LG_1RA1LF_1RA0RE_1RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2405_04 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1RG_1RE0RD_0LA0RA_1LA1LF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1LG_1LE0LD_0RA0LA_1RA1RF_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2405_05 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LD1RD_0RE0RG_1LF---_1LA0LA_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0RD1LD_0LE0LG_1RF---_1RA0RA_1LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2405_06 : ~halts (TM_from_str "1RB0LF_0RC0RG_1RD0RD_1LE0LF_0LE0LA_1RA0LA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_1LD0LD_1RE0RF_0RE0RA_1LA0RA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2405_07 : ~halts (TM_from_str "1RB0LF_0RC1LE_1RD0RB_1RE1LA_1LC0LG_1RD0LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RE_1LD0LB_1LE1RA_1RC0RG_1LD0RD_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2405_08 : ~halts (TM_from_str "1RB0LF_0RC1RA_1LD1RE_1LC0LG_---0RA_1RC1LF_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LA_1RD1LE_1RC0RG_---0LA_1LC1RF_1LB1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2405_09 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD1LE_1LC---_1LF0RB_1LA1LG_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_1RD1RE_1RC---_1RF0LB_1RA1RG_1LF1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2405_10 : ~halts (TM_from_str "1RB0LF_0RC1RG_1RD1RB_1RE0RD_1RF0RC_1LA0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_1LD1LB_1LE0LD_1LF0LC_1RA0RF_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2405_11 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RB1LD_1LE---_1LB1RG_1LA0RG_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1LB1RD_1RE---_1RB1LG_1RA0LG_0RE1LF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2405_12 : ~halts (TM_from_str "1RB0LF_1LC0RE_---0LD_1LA0LG_1RF0LE_1RA1RB_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_---0RD_1RA0RG_1LF0RE_1LA1LB_1RB0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2405_13 : ~halts (TM_from_str "1RB0LF_1LC0RF_1LF0RD_0RG1RE_1RF1RC_1LA1LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LF_1RF0LD_0LG1LE_1LF1LC_1RA1RE_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2405_14 : ~halts (TM_from_str "1RB0LF_1LC0RG_0LD1LB_1RE1LD_1LA0LC_1RG---_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_0RD1RB_1LE1RD_1RA0RC_1LG---_0LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2405_15 : ~halts (TM_from_str "1RB0LF_1LC1LA_---1LD_1LE0RG_1LA0RC_1LG0LB_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RA_---1RD_1RE0LG_1RA0LC_1RG0RB_1LD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2405_16 : ~halts (TM_from_str "1RB0LF_1LC1LD_1LA0LB_1LG0RE_1LA1RF_1RD0RC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1RD_1RA0RB_1RG0LE_1RA1LF_1LD0LC_---1RF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2405_17 : ~halts (TM_from_str "1RB0LF_1LC1RE_---1LD_1RE0LG_0RB0RA_1RB1LF_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_---1RD_1LE0RG_0LB0LA_1LB1RF_1LE0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2405_18 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RF_1LE0RG_1RG1LF_1RA0LE_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LF_1RE0LG_1LG1RF_1LA0RE_0RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2405_19 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RG_1LE0RF_1LC1LF_1RC0LA_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LG_1RE0LF_1RC1RF_1LC0RA_1RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2405_20 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RE_0LA1LD_---1LB_1RA0LG_1LA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LE_0RA1RD_---1RB_1LA0RG_1RA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2405_21 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LD0RG_1RB1LE_0LA1LA_1LA0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_0RD0LG_1LB1RE_0RA1RA_1RA0RB_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2405_22 : ~halts (TM_from_str "1RB0LF_1RC0RE_0RD1RE_1LA0RG_1LF1RB_0LA1LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_0LD1LE_1RA0LG_1RF1LB_0RA1RA_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2405_23 : ~halts (TM_from_str "1RB0LF_1RC0RF_0LD0LE_0RC1LD_0RB1LF_1RG1LC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_0RD0RE_0LC1RD_0LB1RF_1LG1RC_---1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2405_24 : ~halts (TM_from_str "1RB0LF_1RC1LF_0RD---_1RE1RD_1LF0RA_0LG1LE_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RF_0LD---_1LE1LD_1RF0LA_0RG1RE_0RB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
