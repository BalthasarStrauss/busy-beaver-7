(* CTL7D_2685.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2685) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2685_00 : ~halts (TM_from_str "1RB0RG_1RC0LD_1LD0RA_1RA0LE_0LC0LF_0LD1LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RD_1RD0LA_1LA0RE_0RC0RF_0RD1RE_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2685_01 : ~halts (TM_from_str "1RB0RG_1RC0LE_1LD0RF_0RA0LB_1LF1RD_0LA1RD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RE_1RD0LF_0LA0RB_1RF1LD_0RA1LD_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2685_02 : ~halts (TM_from_str "1RB0RG_1RC0LF_1RD---_0LE0RA_1LF1LF_1RG0LE_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0RF_1LD---_0RE0LA_1RF1RF_1LG0RE_0RB1RG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2685_03 : ~halts (TM_from_str "1RB0RG_1RC0RC_1RD0RD_0LE0RE_1RA1LF_1LD0LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LC_1LD0LD_0RE0LE_1LA1RF_1RD0RF_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2685_04 : ~halts (TM_from_str "1RB0RG_1RC1LF_1LD0RA_---1LE_1RC1RB_1RB0LB_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1RF_1RD0LA_---1RE_1LC1LB_1LB0RB_1LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2685_05 : ~halts (TM_from_str "1RB0RG_1RC1RA_1LD0RC_1RB0LE_1RD0LF_1RC1LE_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LA_1RD0LC_1LB0RE_1LD0RF_1LC1RE_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2685_06 : ~halts (TM_from_str "1RB0RG_1RC1RD_0RD1RA_1LE0RF_0LF0RD_0LA0LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_0LD1LA_1RE0LF_0RF0LD_0RA0RE_0RF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2685_07 : ~halts (TM_from_str "1RB0RG_1RC1RD_1LD1RA_1RE0LD_1LF---_1LB1LF_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LD_1RD1LA_1LE0RD_1RF---_1RB1RF_0RD0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2685_08 : ~halts (TM_from_str "1RB0RG_1RC1RE_0LD---_1RA1LE_1LF0LD_1RG1LD_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC1LE_0RD---_1LA1RE_1RF0RD_1LG1RD_1RF1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2685_09 : ~halts (TM_from_str "1RB1LA_0LB0RC_1RD0LB_1LE0RA_1LF0LD_0LA1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0RB0LC_1LD0RB_1RE0LA_1RF0RD_0RA1RG_0RE---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2685_10 : ~halts (TM_from_str "1RB1LA_0RC1LF_1RD0LD_0RE1LG_1LF1RD_1RA0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RF_1LD0RD_0LE1RG_1RF1LD_1LA0RC_---0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2685_11 : ~halts (TM_from_str "1RB1LA_0RC1RB_0LD1RF_0LE---_0LA1LE_1RG0LE_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_0RD1LF_0RE---_0RA1RE_1LG0RE_0LB1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2685_12 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_0LA1LE_1RE1LF_---1LG_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_0RA1RE_1LE1RF_---1RG_1LB0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2685_13 : ~halts (TM_from_str "1RB1LA_0RC1RB_1LD1RC_1RE1LF_1RA1LF_---1LG_0LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1LB_1RD1LC_1LE1RF_1LA1RF_---1RG_0RA0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2685_14 : ~halts (TM_from_str "1RB1LA_1LA1LC_1LG1RD_1RC0LE_---0LF_1LD0RC_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RA1RC_1RG1LD_1LC0RE_---0RF_1RD0LC_1RB0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2685_15 : ~halts (TM_from_str "1RB1LA_1LC0RA_0RF1LD_1RC1LE_1LC0LG_---1RD_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_0LF1RD_1LC1RE_1RC0RG_---1LD_1RA0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2685_16 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LD1LC_0RD0LE_1LA0LF_1LG1LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RD1RC_0LD0RE_1RA0RF_1RG1RD_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2685_17 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LD0LC_0RA0LE_1RB0LF_1RG1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RD0RC_0LA0RE_1LB0RF_1LG1RG_0LD---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2685_18 : ~halts (TM_from_str "1RB1LA_1LC0RE_1LF0LD_0RE0LC_1LB1RA_1RF0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1RF0RD_0LE0RC_1RB1LA_1LF0LG_---1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2685_19 : ~halts (TM_from_str "1RB1LA_1LC0RE_1RB1LD_1RE0LC_1RG1RF_0LC1RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LE_1LB1RD_1LE0RC_1LG1LF_0RC1LA_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2685_20 : ~halts (TM_from_str "1RB1LA_1LC1LC_1RA1RD_0RG1LE_---0LF_1RD0LD_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RC_1LA1LD_0LG1RE_---0RF_1LD0RD_1RC1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2685_21 : ~halts (TM_from_str "1RB1LA_1LC1LG_---0LD_1RE0LE_0RF1LC_1LG1RE_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RG_---0RD_1LE0RE_0LF1RC_1RG1LE_1LA0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2685_22 : ~halts (TM_from_str "1RB1LA_1LC1RD_1LG1LA_1LF1RE_1RF0LF_1RC0RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LD_1RG1RA_1RF1LE_1LF0RF_1LC0LF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2685_23 : ~halts (TM_from_str "1RB1LA_1LC1RE_0LA1LD_1RA0LC_1RG0RF_0RC0RB_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LE_0RA1RD_1LA0RC_1LG0LF_0LC0LB_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2685_24 : ~halts (TM_from_str "1RB1LA_1LC1RF_---1LD_0LE0RC_1RF0LG_0RB0RG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1LF_---1RD_0RE0LC_1LF0RG_0LB0LG_1LB0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
