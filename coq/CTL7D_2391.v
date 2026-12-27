(* CTL7D_2391.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2391) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2391_00 : ~halts (TM_from_str "1RB1LG_1LC0LF_0LE0LD_1LB0RD_1RA0LA_---0RE_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RF_0RE0RD_1RB0LD_1LA0RA_---0LE_1RB0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2391_01 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LF1RD_0LF0RE_1LA1RC_1LE1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_1RF1LD_0RF0LE_1RA1LC_1RE1RD_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2391_02 : ~halts (TM_from_str "1RB1LG_1LC0RE_---1RD_1LG1LB_1RA0LF_1LE0LD_1RB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_---1LD_1RG1RB_1LA0RF_1RE0RD_1LB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2391_03 : ~halts (TM_from_str "1RB1LG_1LC1LB_1RF0LD_1RE0LE_1RF1LA_1LE0RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RB_1LF0RD_1LE0RE_1LF1RA_1RE0LC_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2391_04 : ~halts (TM_from_str "1RB1LG_1LC1LD_1LA0LB_1LB1RE_1RF0RD_0LE0RF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RD_1RA0RB_1RB1LE_1LF0LD_0RE0LF_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2391_05 : ~halts (TM_from_str "1RB1LG_1LC1RB_1RB1LD_1RE0LA_0LC0RF_1LC1RE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LB_1LB1RD_1LE0RA_0RC0LF_1RC1LE_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2391_06 : ~halts (TM_from_str "1RB1LG_1RC0LE_1RD1RF_1LE1RG_1LB0LB_0LG---_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RE_1LD1LF_1RE1LG_1RB0RB_0RG---_1LA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2391_07 : ~halts (TM_from_str "1RB1LG_1RC0LF_1LD0RA_0RB1LE_---1LA_1LB1RA_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0RF_1RD0LA_0LB1RE_---1RA_1RB1LA_0RA1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2391_08 : ~halts (TM_from_str "1RB1LG_1RC0RF_1RD0LA_1LE0RD_0RC1LB_---0LD_0LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC0LF_1LD0RA_1RE0LD_0LC1RB_---0RD_0RB0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2391_09 : ~halts (TM_from_str "1RB1LG_1RC1RA_0LD1LC_1LA0LE_---1LF_1LA0RC_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LA_0RD1RC_1RA0RE_---1RF_1RA0LC_0RD0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2391_10 : ~halts (TM_from_str "1RB1LG_1RC1RB_1LD0LA_0LF0LE_1RA1LD_0RA0LC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1LC1LB_1RD0RA_0RF0RE_1LA1RD_0LA0RC_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2391_11 : ~halts (TM_from_str "1RB1RA_0RC0LG_1RD---_1LE0RD_1RF0LD_1RG0RE_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0RG_1LD---_1RE0LD_1LF0RD_1LG0LE_1RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2391_12 : ~halts (TM_from_str "1RB1RA_1LC0RA_0LF0LD_1LE1LC_1LC0LE_1LG1LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_0RF0RD_1RE1RC_1RC0RE_1RG1RB_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2391_13 : ~halts (TM_from_str "1RB1RA_1LC0RB_1LD1LD_1LE1LG_1LF1LC_1RA0LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_1RD1RD_1RE1RG_1RF1RC_1LA0RE_---0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2391_14 : ~halts (TM_from_str "1RB1RA_1LC0RD_1LG1LA_0RF0RE_1LD1RB_---1LB_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LD_1RG1RA_0LF0LE_1RD1LB_---1RB_0RA0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2391_15 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RF0LD_1LA0LC_1RF0RG_1RA0LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LF0RD_1RA0RC_1LF0LG_1LA0RA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2391_16 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RF0LD_1RA0LC_1RF0RG_1LA1RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LE_1LF0RD_1LA0RC_1LF0LG_1RA1LB_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2391_17 : ~halts (TM_from_str "1RB1RA_1LC0RF_0LD0LB_1LE0LC_1RC0RD_1RG---_1LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LF_0RD0RB_1RE0RC_1LC0LD_1LG---_1RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2391_18 : ~halts (TM_from_str "1RB1RA_1LC1LA_0LG0LD_0RE1LG_1RF---_0RE1RA_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RA_0RG0RD_0LE1RG_1LF---_0LE1LA_0RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2391_19 : ~halts (TM_from_str "1RB1RA_1LC1RC_0LE1LD_0LB1RE_1RF0RG_1LA---_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LC_0RE1RD_0RB1LE_1LF0LG_1RA---_1RB0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2391_20 : ~halts (TM_from_str "1RB1RA_1RC0LB_1RD0RB_1LE1RG_1LF0LE_0LG1LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RB_1LD0LB_1RE1LG_1RF0RE_0RG1RA_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2391_21 : ~halts (TM_from_str "1RB1RA_1RC0LE_0RD0LC_1RE0RF_1LC1LE_1RG0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0RE_0LD0RC_1LE0LF_1RC1RE_1LG0RF_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2391_22 : ~halts (TM_from_str "1RB1RA_1RC0RC_1RD0RE_1LE1LG_1LA0LF_1LE1LC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1LC0LC_1LD0LE_1RE1RG_1RA0RF_1RE1RC_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2391_23 : ~halts (TM_from_str "1RB1RB_1LC0RE_1RD1RC_1LE1RG_1RB0LF_1LE0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LE_1LD1LC_1RE1LG_1LB0RF_1RE0RE_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2391_24 : ~halts (TM_from_str "1RB1RB_1LC1RG_1LE1LD_1LC0LC_0RF1RB_---1RB_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC1LG_1RE1RD_1RC0RC_0LF1LB_---1LB_1LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
