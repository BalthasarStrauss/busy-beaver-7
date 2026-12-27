(* CTL7D_5272.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5272) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5272_00 : ~halts (TM_from_str "1RB1RD_1LC0RE_0LF1LD_1RA0LD_1RG0RB_1LF1LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_0RF1RD_1LA0RD_1LG0LB_1RF1RA_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5272_01 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RA1LD_0RE1RG_1LB0LF_1LB---_0RC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_0LA1RD_0LE1LG_1RB0RF_1RB---_0LC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5272_02 : ~halts (TM_from_str "1RB1RD_1LC1LG_0RA0LB_1RE0RF_---0RF_1LB1RA_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1RG_0LA0RB_1LE0LF_---0LF_1RB1LA_0RF1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5272_03 : ~halts (TM_from_str "1RB1RD_1LC1RB_1LD0LB_1RE0LG_0RA1RF_0RE1RE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LB_1RD0RB_1LE0RG_0LA1LF_0LE1LE_---1LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5272_04 : ~halts (TM_from_str "1RB1RD_1LC1RF_1RD1LB_0RA0RE_0LB1RA_1RG0LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LF_1LD1RB_0LA0LE_0RB1LA_1LG0RD_---0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5272_05 : ~halts (TM_from_str "1RB1RD_1LC1RG_1LD0LB_1RE0RA_0RA1RF_0RE1RE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1RD0RB_1LE0LA_0LA1LF_0LE1LE_1RC---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5272_06 : ~halts (TM_from_str "1RB1RD_1LC1RG_1LD0LB_1RE0RA_1LA1RF_0RE0LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC1LG_1RD0RB_1LE0LA_1RA1LF_0LE0RA_1RC---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5272_07 : ~halts (TM_from_str "1RB1RD_1RC---_0LD1LE_0RF0LC_1LC0LA_1RA1RG_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC---_0RD1RE_0LF0RC_1RC0RA_1LA1LG_1LE1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5272_08 : ~halts (TM_from_str "1RB1RD_1RC1RA_0LA0LE_1LC1RF_0LF0LD_0RG0LB_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1LC1LA_0RA0RE_1RC1LF_0RF0RD_0LG0RB_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5272_09 : ~halts (TM_from_str "1RB1RE_0LC1RC_1LD1LC_1LE1LF_1LF0RF_0RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0RC1LC_1RD1RC_1RE1RF_1RF0LF_0LG0RC_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5272_10 : ~halts (TM_from_str "1RB1RE_0RC0RG_0LD1LE_1LE0LG_0RF1LC_---1RB_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_0LC0LG_0RD1RE_1RE0RG_0LF1RC_---1LB_1LA1RC") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5272_11 : ~halts (TM_from_str "1RB1RE_1LC0LA_0RA0LD_1LB0LD_0LF1RF_0RC0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0LA0RD_1RB0RD_0RF1LF_0LC0LG_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5272_12 : ~halts (TM_from_str "1RB1RE_1LC0LC_1LD1LB_0RA0LD_0LD1RF_---1LG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RC_1RD1RB_0LA0RD_0RD1LF_---1RG_0LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5272_13 : ~halts (TM_from_str "1RB1RE_1LC0LD_1LD0LB_0RA0LE_0RB1RF_0RA0RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_1RD0RB_0LA0RE_0LB1LF_0LA0LG_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5272_14 : ~halts (TM_from_str "1RB1RE_1LC0LF_1RD1LB_1LB0RA_0RG0RD_1LA1LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1LD1RB_1RB0LA_0LG0LD_1RA1RA_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5272_15 : ~halts (TM_from_str "1RB1RE_1LC0LG_0RA0LD_1LB0LD_0RD1RF_0RC---_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RG_0LA0RD_1RB0RD_0LD1LF_0LC---_0LF1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5272_16 : ~halts (TM_from_str "1RB1RE_1LC0RA_0LF0LD_1RE0LG_1LF1RE_1RD0LB_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_0RF0RD_1LE0RG_1RF1LE_1LD0RB_1RA---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5272_17 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0LD_0RD0LF_1RG1RF_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0RD_0LD0RF_1LG1LF_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5272_18 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0LD_0RG1RF_0RC---_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0RD_0LG1LF_0LC---_1RB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5272_19 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB1LF_0RG1RF_0RC---_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1RF_0LG1LF_0LC---_1RB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5272_20 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB1LF_0RG1RF_0RC---_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1RF_0LG1LF_0LC---_1RB0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5272_21 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB1LF_0RG1RF_0RC---_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1RF_0LG1LF_0LC---_1RB1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5272_22 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB1LF_0RG1RF_0RC---_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1RF_0LG1LF_0LC---_1LD0RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5272_23 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB1LF_1LF1RF_0RC0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1RF_1RF1LF_0LC0RG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5272_24 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB1LF_1LF1RF_0RC0RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB1RF_1RF1LF_0LC0LG_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
