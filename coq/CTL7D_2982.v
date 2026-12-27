(* CTL7D_2982.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2982) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2982_00 : ~halts (TM_from_str "1RB1RA_1LC0RF_1RE0LD_0RB0LC_1RA1RB_1RE0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_1LE0RD_0LB0RC_1LA1LB_1LE0LG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2982_01 : ~halts (TM_from_str "1RB1RA_1LC0RG_1RE0LD_1LC0LC_1RA0RF_1RE---_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LG_1LE0RD_1RC0RC_1LA0LF_1LE---_1RD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2982_02 : ~halts (TM_from_str "1RB1RA_1LC1LB_1RA0LD_1LC0LE_1RF1LE_1LG0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RB_1LA0RD_1RC0RE_1LF1RE_1RG0LA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2982_03 : ~halts (TM_from_str "1RB1RA_1LC1RA_1RB0LD_1LE1LG_0LF0LE_1RF0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LA_1LB0RD_1RE1RG_0RF0RE_1LF0LA_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2982_04 : ~halts (TM_from_str "1RB1RA_1LC1RC_1LG0LD_1RE0RD_1LF0LC_0RA1LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LC_1RG0RD_1LE0LD_1RF0RC_0LA1RE_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2982_05 : ~halts (TM_from_str "1RB1RA_1LC1RF_1LE1LD_1LC1LF_0LF---_1LG0LD_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LF_1RE1RD_1RC1RF_0RF---_1RG0RD_0LA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2982_06 : ~halts (TM_from_str "1RB1RA_1RC---_1RD0RD_1LE0LA_0LF0LE_1RG0RD_0RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC---_1LD0LD_1RE0RA_0RF0RE_1LG0LD_0LF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2982_07 : ~halts (TM_from_str "1RB1RA_1RC0LE_1RD1RF_1LE0RB_1LA0LF_1RB0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_1LD1LF_1RE0LB_1RA0RF_1LB0LG_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2982_08 : ~halts (TM_from_str "1RB1RA_1RC0RG_1LD1LB_---0LE_1LF1LE_0RA1LC_1RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LG_1RD1RB_---0RE_1RF1RE_0LA1RC_1LE0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2982_09 : ~halts (TM_from_str "1RB1RA_1RC1LD_1LB0RE_0LA0LB_0LA1RF_0RG0LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC1RD_1RB0LE_0RA0RB_0RA1LF_0LG0RC_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2982_10 : ~halts (TM_from_str "1RB1RB_0LC1RF_1LD1RC_---1LE_1LF0LA_1RA1LG_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0RC1LF_1RD1LC_---1RE_1RF0RA_1LA1RG_0RD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2982_11 : ~halts (TM_from_str "1RB1RB_0RC0LF_0LC1RD_0RE0RF_1LF1RG_1LB0LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC0RF_0RC1LD_0LE0LF_1RF1LG_1RB0RA_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2982_12 : ~halts (TM_from_str "1RB1RB_0RC1LD_1LA0RF_1LF1LE_0LD1LA_0LA1RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_0LC1RD_1RA0LF_1RF1RE_0RD1RA_0RA1LG_---1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2982_13 : ~halts (TM_from_str "1RB1RB_1LA0LC_---1LD_1LE1LB_0LF0LE_1RF0RG_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RA0RC_---1RD_1RE1RB_0RF0RE_1LF0LG_1RC1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2982_14 : ~halts (TM_from_str "1RB1RB_1LC0RG_1LE1LD_0LC0LA_0RF1RB_---1RE_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LG_1RE1RD_0RC0RA_0LF1LB_---1LE_1LA1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2982_15 : ~halts (TM_from_str "1RB1RB_1LC1RE_1LD1LC_1LE1LB_1RF1LG_---0RA_0LC0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LE_1RD1RC_1RE1RB_1LF1RG_---0LA_0RC0LF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2982_16 : ~halts (TM_from_str "1RB1RB_1RC1RD_1LA---_1LE0RA_1RD0LF_1LG0LE_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LD_1RA---_1RE0LA_1LD0RF_1RG0RE_0RB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2982_17 : ~halts (TM_from_str "1RB1RB_1RC1RF_1LD1LE_1LA0LC_1LC1LC_1RG0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LF_1RD1RE_1RA0RC_1RC1RC_1LG0LA_---1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2982_18 : ~halts (TM_from_str "1RB1RB_1RC1RG_0LD0RD_1RF0LE_1LD1LE_0RA0RB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1LC1LG_0RD0LD_1LF0RE_1RD1RE_0LA0LB_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2982_19 : ~halts (TM_from_str "1RB1RC_0LA0RF_0RD0LD_1LE0LC_1LA1LE_1RG0RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LF_0LD0RD_1RE0RC_1RA1RE_1LG0LE_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2982_20 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LD0LD_---1LE_1LA0LA_1RA0RG_0RD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LF_1RD0RD_---1RE_1RA0RA_1LA0LG_0LD0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2982_21 : ~halts (TM_from_str "1RB1RC_0LA0RF_1LD0RE_0LG0LE_1LF0LB_1RB0RC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RA0LF_1RD0LE_0RG0RE_1RF0RB_1LB0LC_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2982_22 : ~halts (TM_from_str "1RB1RC_0LC---_0RD1RD_1LE1RG_0LF0LE_1RG1LD_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0RC---_0LD1LD_1RE1LG_0RF0RE_1LG1RD_1RC0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2982_23 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LG_1RE0LE_1LF1RA_1RD1LC_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_0LC---_0LD0RG_1LE0RE_1RF1LA_1LD1RC_1LC1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2982_24 : ~halts (TM_from_str "1RB1RC_1LC---_0RA1LD_0LE0RF_1RC1LD_0LG1RG_0LD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RC---_0LA1RD_0RE0LF_1LC1RD_0RG1LG_0RD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
