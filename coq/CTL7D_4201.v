(* CTL7D_4201.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4201) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4201_00 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RD0LD_1RA0LC_0RF0RG_1LD0LD_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1LD0RD_1LA0RC_0LF0LG_1RD0RD_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4201_01 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LA0RD_1RC0RE_0LC0LF_0RD0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RA0LD_1LC0LE_0RC0RF_0LD0RG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4201_02 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RD1RC_1LA1RG_1LA0LA_1LG1RB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1LD1LC_1RA1LG_1RA0RA_1RG1LB_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4201_03 : ~halts (TM_from_str "1RB0LE_1LC0RG_1LD1LB_0RA0LE_0LF---_1RG0LC_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LG_1RD1RB_0LA0RE_0RF---_1LG0RC_0LA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4201_04 : ~halts (TM_from_str "1RB0LE_1LC1LC_1LG1LD_1LE0LA_0RF1LC_0RA1RF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RC_1RG1RD_1RE0RA_0LF1RC_0LA1LF_0RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4201_05 : ~halts (TM_from_str "1RB0LE_1LC1LF_1LE1RD_0RG1RC_1RC1LB_1LA1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RF_1RE1LD_0LG1LC_1LC1RB_1RA1LA_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4201_06 : ~halts (TM_from_str "1RB0LE_1LC1RE_1RG1LD_1LE0LC_0RA1LF_0LC0LB_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_1LG1RD_1RE0RC_0LA1RF_0RC0RB_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4201_07 : ~halts (TM_from_str "1RB0LE_1LC1RG_0LA1LD_0LE1LC_1RF1LE_0RA0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_0RA1RD_0RE1RC_1LF1RE_0LA0RD_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4201_08 : ~halts (TM_from_str "1RB0LE_1RC---_1RD1RG_1LE0RC_0LA1LF_0RA0LC_0RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD1LG_1RE0LC_0RA1RF_0LA0RC_0LF1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4201_09 : ~halts (TM_from_str "1RB0LE_1RC0LC_1RD1RC_1LA0RF_1LC0LA_1RB1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RC_1LD1LC_1RA0LF_1RC0RA_1LB1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4201_10 : ~halts (TM_from_str "1RB0LE_1RC0LD_1RD0RA_1RE0LF_1LF0RG_0LC1LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RD_1LD0LA_1LE0RF_1RF0LG_0RC1RA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4201_11 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD1LG_0LE1RA_1LA1LF_0LC---_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD1RG_0RE1LA_1RA1RF_0RC---_1RC0RB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4201_12 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RD_1LA0RF_1LA0LE_1LB1RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LD_1RA0LF_1RA0RE_1RB1LG_1LD---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4201_13 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RE_1LA1RB_1LA0LF_1RG1LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LE_1RA1LB_1RA0RF_1LG1RE_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4201_14 : ~halts (TM_from_str "1RB0LE_1RC0RA_1RD0RG_1LA1RB_1LF0LA_0LD0LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_1LD0LG_1RA1LB_1RF0RA_0RD0RE_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4201_15 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LD0RA_1LG1RE_1LF0LC_1LA0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LB_0RD0LA_1RG1LE_1RF0RC_1RA0RF_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4201_16 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LB0RB_1RF1LE_1LA0LA_---0RG_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RB0LB_1LF1RE_1RA0RA_---0LG_1LB0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4201_17 : ~halts (TM_from_str "1RB0LE_1RC0RF_0RD---_1LE0LG_1LA0LD_1RA0RE_0RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_0LD---_1RE0RG_1RA0RD_1LA0LE_0LC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4201_18 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD1RC_0RA0LC_1LA1RD_1RA0RG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD1LC_0LA0RC_1RA1LD_1LA0LG_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4201_19 : ~halts (TM_from_str "1RB0LE_1RC1LA_0RD0RF_1LE0RF_0LA1LA_1RG---_0RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1RA_0LD0LF_1RE0LF_0RA1RA_1LG---_0LB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4201_20 : ~halts (TM_from_str "1RB0LE_1RC1RD_0RD0RG_1LE0RE_0LF0LA_0RA0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_0LD0LG_1RE0LE_0RF0RA_0LA0LG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4201_21 : ~halts (TM_from_str "1RB0LE_1RC1RD_1LD1RF_1LE1RB_0RC1LA_1RG0RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LD_1RD1LF_1RE1LB_0LC1RA_1LG0LC_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4201_22 : ~halts (TM_from_str "1RB0LE_1RC1RE_1LD0LF_0RB0LA_1RC0RE_---1LG_1LG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LE_1RD0RF_0LB0RA_1LC0LE_---1RG_1RG1RC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4201_23 : ~halts (TM_from_str "1RB0LE_1RC1RF_0RD0RE_0LE---_1LA1LE_0RA1RG_0LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LF_0LD0LE_0RE---_1RA1RE_0LA1LG_0RC0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4201_24 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RD_1LE1RD_0RB1LF_---0LC_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC1LG_1RD0LD_1RE1LD_0LB1RF_---0RC_1LC1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
