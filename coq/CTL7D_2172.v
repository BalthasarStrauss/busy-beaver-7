(* CTL7D_2172.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2172) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2172_00 : ~halts (TM_from_str "1RB0LE_1LC1LE_0LD1LC_1RA0LA_0LG0RF_0RG0RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RE_0RD1RC_1LA0RA_0RG0LF_0LG0LC_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2172_01 : ~halts (TM_from_str "1RB0LE_1LC1RD_0RC1LA_0RB1RA_---1LF_0LG1LF_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_0LC1RA_0LB1LA_---1RF_0RG1RF_1RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2172_02 : ~halts (TM_from_str "1RB0LE_1LC1RD_1LA0LD_1RA0RB_0LF1RB_---1LG_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_1RA0RD_1LA0LB_0RF1LB_---1RG_1RF0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2172_03 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LD0LC_1LA1LD_1RA1RF_1LG0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_1RD0RC_1RA1RD_1LA1LF_1RG0LA_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2172_04 : ~halts (TM_from_str "1RB0LE_1LC1RE_1RD0LC_1LA1RG_1RF1LE_0RB0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_1LD0RC_1RA1LG_1LF1RE_0LB0RB_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2172_05 : ~halts (TM_from_str "1RB0LE_1LC1RE_1RF0RD_1LA1LD_1LF0RC_1RD0LG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_1LF0LD_1RA1RD_1RF0LC_1LD0RG_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2172_06 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LE0LD_0LC0LG_1RE0RB_1LF0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_0RE0RD_0RC0RG_1LE0LB_1RF0RA_---1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2172_07 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RD0LC_0LA0RB_1LC0LA_0RA1RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1LD0RC_0RA0LB_1RC0RA_0LA1LG_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2172_08 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RE0LD_0LC1LC_1RA0LG_0RC0LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1LE0RD_0RC1RC_1LA0RG_0LC0RE_---0LE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2172_09 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RB0LD_1RE1LC_1LF0RD_---1LA_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1LB0RD_1LE1RC_1RF0LD_---1RA_1RD1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2172_10 : ~halts (TM_from_str "1RB0LE_1RC---_1RD1RC_1LA0RF_1LC0LA_0RG1RB_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD1LC_1RA0LF_1RC0RA_0LG1LB_0RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2172_11 : ~halts (TM_from_str "1RB0LE_1RC0LD_0RD1RF_1LD1RA_1RC0LA_0RE0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RD_0LD1LF_1RD1LA_1LC0RA_0LE0LG_1RE---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2172_12 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LD---_1LA1LE_1LF0RF_1RG1LC_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RD_1RD---_1RA1RE_1RF0LF_1LG1RC_0RE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2172_13 : ~halts (TM_from_str "1RB0LE_1RC0LD_1LD1LA_1RE1LC_0RF1RE_1RG1RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RD_1RD1RA_1LE1RC_0LF1LE_1LG1LC_---1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2172_14 : ~halts (TM_from_str "1RB0LE_1RC0LE_1LD0RF_0LC0LA_0LB1RF_0RG---_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RE_1RD0LF_0RC0RA_0RB1LF_0LG---_1LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2172_15 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD0LD_1LE1RF_1LA0LD_0LF0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD0RD_1RE1LF_1RA0RD_0RF0LG_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2172_16 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD1RF_1LD0LA_1LA0LA_---0RG_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD1LF_1RD0RA_1RA0RA_---0LG_0RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2172_17 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RC_1LG1LE_1LA1LF_0LC---_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LC_1RG1RE_1RA1RF_0RC---_1RE0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2172_18 : ~halts (TM_from_str "1RB0LE_1RC0RA_1LD0RD_1RF0LA_1LA1RG_1RG1LB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1RD0LD_1LF0RA_1RA1LG_1LG1RB_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2172_19 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1RB_1LB0RG_1LF---_0LG0LF_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD1LB_1RB0LG_1RF---_0RG0RF_1RA0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2172_20 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD1RC_1LA1RF_1LA0LA_0RG---_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD1LC_1RA1LF_1RA0RA_0LG---_1LB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2172_21 : ~halts (TM_from_str "1RB0LE_1RC0RC_1LD0RF_0RF0LA_0LB1LG_1LA1RB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LC_1RD0LF_0LF0RA_0RB1RG_1RA1LB_---1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2172_22 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RA_1LE1RG_1LA1LF_1RC1LE_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LC_1LD1LA_1RE1LG_1RA1RF_1LC1RE_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2172_23 : ~halts (TM_from_str "1RB0LE_1RC0RD_0LB0LB_1RE1LD_1RF1LG_1LD1LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_0RB0RB_1LE1RD_1LF1RG_1RD1RC_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2172_24 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LB0LB_1RE1LD_1RG1LF_---0LA_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RB0RB_1LE1RD_1LG1RF_---0RA_1RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
