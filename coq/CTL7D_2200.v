(* CTL7D_2200.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2200) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2200_00 : ~halts (TM_from_str "1RB1RF_1RC0LB_1LD0RD_1RE1LB_1RA0RC_0RG1LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_1RD0LD_1LE1RB_1LA0LC_0LG1RF_---1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2200_01 : ~halts (TM_from_str "1RB1RF_1RC0LD_1LB1RA_1RA1LE_0RE1LB_0RG---_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RD_1RB1LA_1LA1RE_0LE1RB_0LG---_1LD1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2200_02 : ~halts (TM_from_str "1RB1RF_1RC0LE_0RD0RA_1LE0RD_0LA0LF_0LG0LD_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RE_0LD0LA_1RE0LD_0RA0RF_0RG0RD_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2200_03 : ~halts (TM_from_str "1RB1RF_1RC0RA_1LD0LA_1RC1LE_0LF0LD_1RB0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LA_1RD0RA_1LC1RE_0RF0RD_1LB0RG_---1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2200_04 : ~halts (TM_from_str "1RB1RF_1RC0RB_0LD0LE_1LE0LD_1RA1LG_1LG---_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0LB_0RD0RE_1RE0RD_1LA1RG_1RG---_1RF1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2200_05 : ~halts (TM_from_str "1RB1RF_1RC1LE_1LD1RE_1RF1LC_---0LD_1LF1RG_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC1RE_1RD1LE_1LF1RC_---0RD_1RF1LG_1LG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2200_06 : ~halts (TM_from_str "1RB1RG_0LB1LC_1RD0LA_1LE1RE_1RC0LF_0RA0LB_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RB1RC_1LD0RA_1RE1LE_1LC0RF_0LA0RB_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2200_07 : ~halts (TM_from_str "1RB1RG_0LC0LB_1RC0RD_1RE1LB_0LF0RA_1RG1LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0RB_1LC0LD_1LE1RB_0RF0LA_1LG1RE_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2200_08 : ~halts (TM_from_str "1RB1RG_0LC0RC_1RA0RD_1LE0LC_1LF1RF_1LB0LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LC_1LA0LD_1RE0RC_1RF1LF_1RB0RE_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2200_09 : ~halts (TM_from_str "1RB1RG_0LC0RD_1RF1LD_1LE1LC_1LF1RF_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC0LD_1LF1RD_1RE1RC_1RF1LF_1LG0RC_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2200_10 : ~halts (TM_from_str "1RB1RG_0LC1RF_1LD1RC_1RE0LD_1LF1LF_1RA1LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0RC1LF_1RD1LC_1LE0RD_1RF1RF_1LA1RE_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2200_11 : ~halts (TM_from_str "1RB1RG_0RC---_1RD0LF_1RE0RG_1LF1LG_0LC1LF_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC---_1LD0RF_1LE0LG_1RF1RG_0RC1RF_0LD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2200_12 : ~halts (TM_from_str "1RB1RG_0RC0LA_1LD1LA_0LE---_0RG1LF_0LG0LD_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RA_1RD1RA_0RE---_0LG1RF_0RG0RD_0LB0RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2200_13 : ~halts (TM_from_str "1RB1RG_0RC0LE_1LD1RA_1LE0RF_1RD0LB_0LA1RD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RE_1RD1LA_1RE0LF_1LD0RB_0RA1LD_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2200_14 : ~halts (TM_from_str "1RB1RG_0RC0LE_1RD1LA_1LB0RA_1LB1LF_0RA1LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0RE_1LD1RA_1RB0LA_1RB1RF_0LA1RB_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2200_15 : ~halts (TM_from_str "1RB1RG_0RC0RF_1LD1RB_0LE0LD_1LA1LC_0LF0RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1RD1LB_0RE0RD_1RA1RC_0RF0LA_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2200_16 : ~halts (TM_from_str "1RB1RG_0RC0RF_1RD1LE_0LC---_1LF0LC_1RA0LE_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC0LF_1LD1RE_0RC---_1RF0RC_1LA0RE_0LF1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2200_17 : ~halts (TM_from_str "1RB1RG_0RC1RC_1RD0LD_1RE1RA_1LF1LE_0RD0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LC_1LD0RD_1LE1LA_1RF1RE_0LD0RF_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2200_18 : ~halts (TM_from_str "1RB1RG_0RC1RF_1LD0RE_0LE0RC_0LF0LD_1RA0RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_0LC1LF_1RD0LE_0RE0LC_0RF0RD_1LA0LD_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2200_19 : ~halts (TM_from_str "1RB1RG_1LC---_0LE1LD_1RE1LC_0RF0LD_1RA0RA_1RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_0RE1RD_1LE1RC_0LF0RD_1LA0LA_1LE1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2200_20 : ~halts (TM_from_str "1RB1RG_1LC---_1RE0LD_0LC0LF_1LD0RA_0RB0LC_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC---_1LE0RD_0RC0RF_1RD0LA_0LB0RC_1RD1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2200_21 : ~halts (TM_from_str "1RB1RG_1LC0LD_0LD0LC_0RE1LF_1RE0RA_1LC0LB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RD_0RD0RC_0LE1RF_1LE0LA_1RC0RB_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2200_22 : ~halts (TM_from_str "1RB1RG_1LC0LE_1RF0LD_1RE0LC_1LD---_0RA0LC_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RE_1LF0RD_1LE0RC_1RD---_0LA0RC_0LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2200_23 : ~halts (TM_from_str "1RB1RG_1LC0LF_0RD0LB_1RE1LD_0RA1RC_0LE1LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0RF_0LD0RB_1LE1RD_0LA1LC_0RE1RE_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2200_24 : ~halts (TM_from_str "1RB1RG_1LC0RA_1LA0LD_1LE---_1LF0LF_1LC1LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LG_1RC0LA_1RA0RD_1RE---_1RF0RF_1RC1RG_1RF0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
