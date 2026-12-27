(* CTL7D_4244.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4244) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4244_00 : ~halts (TM_from_str "1RB0LG_1LC0LD_0LE1LD_1LB0RF_1RA0LA_1RA0RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RD_0RE1RD_1RB0LF_1LA0RA_1LA0LC_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4244_01 : ~halts (TM_from_str "1RB0LG_1LC0RD_1LA1LB_---0RE_0RA0LF_1RE1LC_1LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1RA1RB_---0LE_0LA0RF_1LE1RC_1RF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4244_02 : ~halts (TM_from_str "1RB0LG_1LC0RE_1LD1LB_1LA0LC_1LD1RF_1RC0RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1RD1RB_1RA0RC_1RD1LF_1LC0LB_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4244_03 : ~halts (TM_from_str "1RB0LG_1LC0RF_0LD0LD_1RE---_1LF1RE_0RB1LA_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LF_0RD0RD_1LE---_1RF1LE_0LB1RA_1RE0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4244_04 : ~halts (TM_from_str "1RB0LG_1LC1RF_0RD1LB_---0RE_1LA1RD_0RA0LF_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LF_0LD1RB_---0LE_1RA1LD_0LA0RF_1RA0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4244_05 : ~halts (TM_from_str "1RB0LG_1RC---_0RD0RE_1LE1RG_1LF0RD_1RE1LD_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_0LD0LE_1RE1LG_1RF0LD_1LE1RD_1LA0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4244_06 : ~halts (TM_from_str "1RB0LG_1RC---_1RD1LD_1LE0RF_0LA1LE_1LE1RA_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC---_1LD1RD_1RE0LF_0RA1RE_1RE1LA_1LF0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4244_07 : ~halts (TM_from_str "1RB0LG_1RC0LA_0RD0RA_1RE0LF_1LD0RG_1RG---_1LB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0RA_0LD0LA_1LE0RF_1RD0LG_1LG---_1RB1RD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4244_08 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RG_---1LE_1LA1LF_0RG0LC_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LG_---1RE_1RA1RF_0LG0RC_1LB0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4244_09 : ~halts (TM_from_str "1RB0LG_1RC1LD_1LB---_0LE0LD_1RF0LB_0RA1RG_1LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RD_1RB---_0RE0RD_1LF0RB_0LA1LG_1RF0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4244_10 : ~halts (TM_from_str "1RB0LG_1RC1LE_1RD---_1RE0RG_1LF0LA_0LG0RB_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1RE_1LD---_1LE0LG_1RF0RA_0RG0LB_1LC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4244_11 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD0RA_---1LE_1LD1LF_0RB1LD_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD0LA_---1RE_1RD1RF_0LB1RD_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4244_12 : ~halts (TM_from_str "1RB0LG_1RC1RB_0LD0RA_0LA1LE_---1LF_1LG1LD_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_0RD0LA_0RA1RE_---1RF_1RG1RD_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4244_13 : ~halts (TM_from_str "1RB0LG_1RC1RG_1LD0RB_1LE0LE_1LB1RF_0LG---_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LG_1RD0LB_1RE0RE_1RB1LF_0RG---_1RA0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4244_14 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LC0LD_1RE1LD_1RA0RF_0RA0RB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RG_1RC0RD_1LE1RD_1LA0LF_0LA0LB_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4244_15 : ~halts (TM_from_str "1RB0RA_0LC0RC_1RE0LD_1LC1LD_0RF1LF_0RG1RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LC_1LE0RD_1RC1RD_0LF1RF_0LG1LA_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4244_16 : ~halts (TM_from_str "1RB0RA_0LC0RD_1RD0LD_1RE1LC_1RA0LF_0LG1LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LD_1LD0RD_1LE1RC_1LA0RF_0RG1RF_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4244_17 : ~halts (TM_from_str "1RB0RA_0LC1LB_0LE1LD_1RD0RE_1RA1LF_0LA0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1RB_0RE1RD_1LD0LE_1LA1RF_0RA0RG_1RF---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4244_18 : ~halts (TM_from_str "1RB0RA_1LC0LD_0LD1LC_0RE0LC_1RF---_0RE0RG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RD_0RD1RC_0LE0RC_1LF---_0LE0LG_1LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4244_19 : ~halts (TM_from_str "1RB0RA_1LC0RE_1RA0LD_1LB0LD_0LC0RF_1LC0RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_1LA0RD_1RB0RD_0RC0LF_1RC0LG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4244_20 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LD0LB_1RE1LE_1RA1RG_1LB0RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_0RD0RB_1LE1RE_1LA1LG_1RB0LD_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4244_21 : ~halts (TM_from_str "1RB0RA_1LC0RF_0LD0LC_1LE1RA_1RE0RD_1LB0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LF_0RD0RC_1RE1LA_1LE0LD_1RB0LG_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4244_22 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD0LC_1LE0RB_0LF0LE_1LC0LG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1LD0RC_1RE0LB_0RF0RE_1RC0RG_---1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4244_23 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD0LC_1LE0RB_0LF0LE_1LC0LG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1LD0RC_1RE0LB_0RF0RE_1RC0RG_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4244_24 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LE1LD_0LC0RF_1LA0RF_0RG1RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LE_1RE1RD_0RC0LF_1RA0LF_0LG1LB_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
