(* CTL7D_2703.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2703) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2703_00 : ~halts (TM_from_str "1RB0LB_1RC1LB_1RD0RE_0LC1RF_1LE0LA_---1RG_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1RB_1LD0LE_0RC1LF_1RE0RA_---1LG_0LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2703_01 : ~halts (TM_from_str "1RB0LC_0LB1RC_1RD0LA_0RE1RF_1LE1RA_0RC0RG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RB1LC_1LD0RA_0LE1LF_1RE1LA_0LC0LG_1RC---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2703_02 : ~halts (TM_from_str "1RB0LC_0LC0RA_1RA1LD_0LE1LE_1LA1LF_0LG1LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LA_1LA1RD_0RE1RE_1RA1RF_0RG1RD_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2703_03 : ~halts (TM_from_str "1RB0LC_0LC0RC_1RD1LA_0LE0RF_1LA1LE_1RG0RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC0LC_1LD1RA_0RE0LF_1RA1RE_1LG0LA_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2703_04 : ~halts (TM_from_str "1RB0LC_0LC1LC_1RB1LD_1RE1LA_---1RF_0RG1RE_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1RC_1LB1RD_1LE1RA_---1LF_0LG1LE_1LC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2703_05 : ~halts (TM_from_str "1RB0LC_0LC1LD_1RE1LA_1LC1LB_0RF0LD_0RG1RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1RD_1LE1RA_1RC1RB_0LF0RD_0LG1LC_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2703_06 : ~halts (TM_from_str "1RB0LC_0LC1LD_1RE1LA_1LC1LB_0RF0LD_1RG1RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1RD_1LE1RA_1RC1RB_0LF0RD_1LG1LC_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2703_07 : ~halts (TM_from_str "1RB0LC_0LC1RF_1LA1LD_0LE1LC_0RE1LB_1RG0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0RC1LF_1RA1RD_0RE1RC_0LE1RB_1LG0LB_---1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2703_08 : ~halts (TM_from_str "1RB0LC_0RC---_0RD0LF_1RE1RA_1LC0RB_0LG1LE_0LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_0LD0RF_1LE1LA_1RC0LB_0RG1RE_0RA1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2703_09 : ~halts (TM_from_str "1RB0LC_0RC---_1RD0LD_0RE1LA_1LF0LB_0LG1RD_1RE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC---_1LD0RD_0LE1RA_1RF0RB_0RG1LD_1LE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2703_10 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1LF_1LA0RF_0RG1RA_0LD0RB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD1RF_1RA0LF_0LG1LA_0RD0LB_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2703_11 : ~halts (TM_from_str "1RB0LC_0RC0RE_1LD1LF_1LA0RG_0RE1RA_0LD---_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LE_1RD1RF_1RA0LG_0LE1LA_0RD---_0RD0LF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2703_12 : ~halts (TM_from_str "1RB0LC_0RC1RB_1RD1RF_1RE0RG_0LC---_0LG1RA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LB_1LD1LF_1LE0LG_0RC---_0RG1LA_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2703_13 : ~halts (TM_from_str "1RB0LC_0RC1RE_1LD1RG_0RB1LC_0LD0RF_1LA0LB_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_1RD1LG_0LB1RC_0RD0LF_1RA0RB_---0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2703_14 : ~halts (TM_from_str "1RB0LC_0RC1RF_1LC1RD_1RA0LE_1RB0LD_0RE0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LF_1RC1LD_1LA0RE_1LB0RD_0LE0LG_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2703_15 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0LD_1RE1LA_1LG0LF_1RB0RC_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA---_1LD0RD_1LE1RA_1RG0RF_1LB0LC_0LE1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2703_16 : ~halts (TM_from_str "1RB0LC_1LA0LD_0LB0LA_0RD1RE_0RF---_1RG0LA_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RD_0RB0RA_0LD1LE_0LF---_1LG0RA_1LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2703_17 : ~halts (TM_from_str "1RB0LC_1LA0LD_1LA1RG_0RF1RE_1RD1RG_1RB0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0RD_1RA1LG_0LF1LE_1LD1LG_1LB0RE_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2703_18 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD1LF_1LE0LG_1LA0RF_1RE0RE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1RD1RF_1RE0RG_1RA0LF_1LE0LE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2703_19 : ~halts (TM_from_str "1RB0LC_1LA0RE_1RD0LA_1RB1RG_1RF1LA_0RC0RB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_1LD0RA_1LB1LG_1LF1RA_0LC0LB_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2703_20 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD0LC_1RD1LE_---0LF_1RB0RB_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LG_0RD0RC_1LD1RE_---0RF_1LB0LB_1RD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2703_21 : ~halts (TM_from_str "1RB0LC_1LA1LA_1RD0LA_0RE1RG_0RF1RD_1LB---_0LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RA_1LD0RA_0LE1LG_0LF1LD_1RB---_0RC0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2703_22 : ~halts (TM_from_str "1RB0LC_1LA1LD_0LB1LG_1LE1RE_1LB0RF_1RD0RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1RD_0RB1RG_1RE1LE_1RB0LF_1LD0LD_1RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2703_23 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RA0LA_1LB0RE_1RF1RB_1RB1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LD_1LA0RA_1RB0LE_1LF1LB_1LB1LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2703_24 : ~halts (TM_from_str "1RB0LC_1LA1RE_1LD1LA_1RA1RD_0RF---_0RG1RC_1RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_1RD1RA_1LA1LD_0LF---_0LG1LC_1LD1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
