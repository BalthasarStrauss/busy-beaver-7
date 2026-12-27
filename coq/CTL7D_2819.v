(* CTL7D_2819.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2819) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2819_00 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD0LB_0LE0LD_1RE1LC_0RA1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD0RB_0RE0RD_1LE1RC_0LA1LG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2819_01 : ~halts (TM_from_str "1RB0LG_1RC1RF_1LD0RB_1LE0LD_1LA1LC_1LA0RC_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1RD0LB_1RE0RD_1RA1RC_1RA0LC_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2819_02 : ~halts (TM_from_str "1RB0LG_1RC1RF_1RD0RA_0LE---_0LA1LF_1LE0LC_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LF_1LD0LA_0RE---_0RA1RF_1RE0RC_1RA0LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2819_03 : ~halts (TM_from_str "1RB0RA_0RC0RF_0RD1LF_1LD0LE_1RA---_1LG0LF_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LF_0LD1RF_1RD0RE_1LA---_1RG0RF_1LA1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2819_04 : ~halts (TM_from_str "1RB0RA_1LB1LC_0LD0LA_1RE0LC_0RD1RF_1RA0RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RB1RC_0RD0RA_1LE0RC_0LD1LF_1LA0LG_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2819_05 : ~halts (TM_from_str "1RB0RA_1LC0RC_1RA0LD_0RE1LF_0LB0LG_1LE1LD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LC_1LA0RD_0LE1RF_0RB0RG_1RE1RD_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2819_06 : ~halts (TM_from_str "1RB0RA_1LC0RD_0LD0LB_1RA0LE_1LF---_1LG1LB_0LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LD_0RD0RB_1LA0RE_1RF---_1RG1RB_0RC0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2819_07 : ~halts (TM_from_str "1RB0RA_1LC0RF_1RD0LB_0LA1RE_0RD0RF_0LD1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_1LD0RB_0RA1LE_0LD0LF_0RD1LG_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2819_08 : ~halts (TM_from_str "1RB0RA_1LC1LG_1RD0LC_1LE0RF_0LB0LE_1LC1RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1RG_1LD0RC_1RE0LF_0RB0RE_1RC1LA_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2819_09 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD0LC_1LE0RB_0LF0LE_1LC0LG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1LD0RC_1RE0LB_0RF0RE_1RC0RG_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2819_10 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD0LA_1RA0LE_0LD0LF_1LE1LE_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LG_1RD0RA_1LA0RE_0RD0RF_1RE1RE_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2819_11 : ~halts (TM_from_str "1RB0RB_0LB1RC_1RD---_1LE0RG_1RA0LF_1RB0LE_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RB1LC_1LD---_1RE0LG_1LA0RF_1LB0RE_1LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2819_12 : ~halts (TM_from_str "1RB0RB_0LC0LF_1LE0RD_1RE---_0RF0RG_1LB1RC_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0RF_1RE0LD_1LE---_0LF0LG_1RB1LC_1RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2819_13 : ~halts (TM_from_str "1RB0RB_0LC0RF_1RA1LD_1RA1LE_0LF1LC_1LG0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC0LF_1LA1RD_1LA1RE_0RF1RC_1RG0RA_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2819_14 : ~halts (TM_from_str "1RB0RB_0LC1LF_0LE1LD_1LC---_1LA0RB_0LC1RG_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1RF_0RE1RD_1RC---_1RA0LB_0RC1LG_0LA0LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2819_15 : ~halts (TM_from_str "1RB0RB_0LC1RC_1RA1RD_1LE0LG_1LC0LF_0RD1LD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LC_1LA1LD_1RE0RG_1RC0RF_0LD1RD_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2819_16 : ~halts (TM_from_str "1RB0RB_0LC1RG_1LG1LD_1LE0RA_0RF0LA_1RD1RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LG_1RG1RD_1RE0LA_0LF0RA_1LD1LB_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2819_17 : ~halts (TM_from_str "1RB0RB_0RC0LE_0RD1RA_1LE1RG_0LF1LB_1LA0LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0RE_0LD1LA_1RE1LG_0RF1RB_1RA0RB_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2819_18 : ~halts (TM_from_str "1RB0RB_0RC0RF_1RD0RD_1LE0LE_1LF1LD_1RG1LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LF_1LD0LD_1RE0RE_1RF1RD_1LG1RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2819_19 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD1LE_1RE1RG_1LC1RF_0RA0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC1LA_1LD1RE_1LE1LG_1RC1LF_0LA0RC_---1RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2819_20 : ~halts (TM_from_str "1RB0RB_1LC0RF_1RA1LD_1LE0LB_0LF0LG_0RA0LF_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_1LA1RD_1RE0RB_0RF0RG_0LA0RF_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2819_21 : ~halts (TM_from_str "1RB0RB_1LC0RG_0LA1RD_0RB1LE_---0LF_1RD0LD_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LG_0RA1LD_0LB1RE_---0RF_1LD0RD_0RF1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2819_22 : ~halts (TM_from_str "1RB0RB_1LC1LD_0RD1LB_1RF0RE_0RD1RA_1RG0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RD_0LD1RB_1LF0LE_0LD1LA_1LG0RC_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2819_23 : ~halts (TM_from_str "1RB0RB_1LC1LD_1LD0LB_1RE1RG_0LE0RF_1RA0RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RD_1RD0RB_1LE1LG_0RE0LF_1LA0LD_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2819_24 : ~halts (TM_from_str "1RB0RB_1LC1LE_1LA1LD_1LB1RE_0LB0RF_1RG1RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RE_1RA1RD_1RB1LE_0RB0LF_1LG1LC_---1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
