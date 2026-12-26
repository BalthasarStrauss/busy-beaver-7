(* CTL7D_2258.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2258) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2258_00 : ~halts (TM_from_str "1RB1LF_0RC0RC_1RD0LD_1RE1LG_1LA0LB_1RD1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LC_1LD0RD_1LE1RG_1RA0RB_1LD1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2258_01 : ~halts (TM_from_str "1RB1LF_0RC0RD_0LD1RB_0RE0LA_1LE1LF_0LA1LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LD_0RD1LB_0LE0RA_1RE1RF_0RA1RG_0RD---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2258_02 : ~halts (TM_from_str "1RB1LF_0RC0RF_0RD---_0LE0RE_1LA1LD_1RG0LD_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LF_0LD---_0RE0LE_1RA1RD_1LG0RD_0LD1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2258_03 : ~halts (TM_from_str "1RB1LF_0RC0RF_1RD0LF_1RE0LA_1LC---_1RG1LC_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LF_1LD0RF_1LE0RA_1RC---_1LG1RC_1RA0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2258_04 : ~halts (TM_from_str "1RB1LF_0RC0RF_1RD1RB_0RE1LA_0LF---_1LG0LA_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC0LF_1LD1LB_0LE1RA_0RF---_1RG0RA_1LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2258_05 : ~halts (TM_from_str "1RB1LF_0RC1RB_1RD1RB_0LD1LE_1LA1LE_0LE0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LB_1LD1LB_0RD1RE_1RA1RE_0RE0RG_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2258_06 : ~halts (TM_from_str "1RB1LF_0RC1RE_1RD---_1RE0LE_1LA1RG_0LB1LA_1RB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LE_1LD---_1LE0RE_1RA1LG_0RB1RA_1LB0LD") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2258_07 : ~halts (TM_from_str "1RB1LF_0RC1RG_0LD1RA_0LE---_0LA1LE_0RC0LA_1RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1LG_0RD1LA_0RE---_0RA1RE_0LC0RA_1LC0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2258_08 : ~halts (TM_from_str "1RB1LF_1LB1RC_1LA0RD_1RE1RB_0LB---_0LA0LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RB1LC_1RA0LD_1LE1LB_0RB---_0RA0RG_1LC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2258_09 : ~halts (TM_from_str "1RB1LF_1LC---_1RA1RD_1RF0LE_1LD0LD_1RG0RD_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC---_1LA1LD_1LF0RE_1RD0RD_1LG0LD_1RE0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2258_10 : ~halts (TM_from_str "1RB1LF_1LC0LE_1RD0LB_1RA0RC_1LG1LB_1LD0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RE_1LD0RB_1LA0LC_1RG1RB_1RD0LA_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2258_11 : ~halts (TM_from_str "1RB1LF_1LC0LF_1RE0RD_0RG0RB_1LA1RC_1RC0LB_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RF_1LE0LD_0LG0LB_1RA1LC_1LC0RB_0RC---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2258_12 : ~halts (TM_from_str "1RB1LF_1LC0LG_1LE1LD_1LC1LG_1RA0LA_---0RD_0LE0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0RG_1RE1RD_1RC1RG_1LA0RA_---0LD_0RE0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2258_13 : ~halts (TM_from_str "1RB1LF_1LC0RD_---0RD_1RA0LE_1LD0LG_1RB0LD_1LF1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_---0LD_1LA0RE_1RD0RG_1LB0RD_1RF1RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2258_14 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RE1RD_1RE1RC_1LA0LG_1RD1LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_0LE1LD_1LE1LC_1RA0RG_1LD1RE_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2258_15 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LA0LB_0RG0RE_1LB0RF_1LB1RD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RA0RB_0LG0LE_1RB0LF_1RB1LD_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2258_16 : ~halts (TM_from_str "1RB1LF_1LC0RD_1LD0LD_1RE1LC_1LD0RA_1RG0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1RD0RD_1LE1RC_1RD0LA_1LG0RB_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2258_17 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RE1LD_0LC0RG_0RA---_1LF0LE_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1LE1RD_0RC0LG_0LA---_1RF0RE_0RC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2258_18 : ~halts (TM_from_str "1RB1LF_1LC0RF_0RD1RC_1LE---_1LA1LB_0RG0LG_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LF_0LD1LC_1RE---_1RA1RB_0LG0RG_0RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2258_19 : ~halts (TM_from_str "1RB1LF_1LC0RG_1RE1LD_1LB---_0LF0LA_0LC1LA_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_1LE1RD_1RB---_0RF0RA_0RC1RA_1RC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2258_20 : ~halts (TM_from_str "1RB1LF_1LC1LD_1LE0RB_1RC1RG_---1RA_1LA0LA_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RD_1RE0LB_1LC1LG_---1LA_1RA0RA_0LE0LD") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2258_21 : ~halts (TM_from_str "1RB1LF_1LC1RB_1LE0RD_0RG1RC_1LA0RA_0LC---_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LB_1RE0LD_0LG1LC_1RA0LA_0RC---_0LC1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2258_22 : ~halts (TM_from_str "1RB1LF_1LC1RC_1RG1LD_0LE0RG_0LF---_1RA0LF_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LC_1LG1RD_0RE0LG_0RF---_1LA0RF_1RD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2258_23 : ~halts (TM_from_str "1RB1LF_1LC1RC_1RG1LD_0LE0RG_1RF---_1RA0LF_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LC_1LG1RD_0RE0LG_1LF---_1LA0RF_1RD0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2258_24 : ~halts (TM_from_str "1RB1LF_1LC1RD_1RG1LA_0LA0RE_1LD0RC_0LA0RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_1LG1RA_0RA0LE_1RD0LC_0RA0LA_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
