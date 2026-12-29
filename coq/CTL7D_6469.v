(* CTL7D_6469.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6469) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6469_00 : ~halts (TM_from_str "1RB---_0RC0LA_0RD0LB_1LE1RD_1LC1LF_1LG0LE_1RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RA_0LD0RB_1RE1LD_1RC1RF_1RG0RE_1LG0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6469_01 : ~halts (TM_from_str "1RB---_0RC0LC_0LD1RF_1LE0RG_1LC0LA_0LD1LD_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_0RD1LF_1RE0LG_1RC0RA_0RD1RD_0LB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6469_02 : ~halts (TM_from_str "1RB---_0RC0LE_0LD0RA_1LB0LG_1LF0RG_1RC0LC_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RE_0RD0LA_1RB0RG_1RF0LG_1LC0RC_1RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6469_03 : ~halts (TM_from_str "1RB---_0RC0LG_0RD1RG_0RE0RB_1LF---_0LF1RA_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RG_0LD1LG_0LE0LB_1RF---_0RF1LA_1RB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6469_04 : ~halts (TM_from_str "1RB---_0RC0RA_0LD0RA_1LE0LF_0RB0LF_1LG1LA_1RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LA_0RD0LA_1RE0RF_0LB0RF_1RG1RA_1LB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6469_05 : ~halts (TM_from_str "1RB---_0RC1RF_0LD0RF_1LE0RF_0LG0LA_0RB0LD_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LF_0RD0LF_1RE0LF_0RG0RA_0LB0RD_1RD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6469_06 : ~halts (TM_from_str "1RB---_1LC0LA_1RG0LD_0LE0RC_1LF0LB_0RD0LB_0RD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RA_1LG0RD_0RE0LC_1RF0RB_0LD0RB_0LD0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6469_07 : ~halts (TM_from_str "1RB---_1LC0RE_0LA1LD_1LE1LF_1RB1RE_0LB0LG_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RA1RD_1RE1RF_1LB1LE_0RB0RG_0LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6469_08 : ~halts (TM_from_str "1RB---_1LC1RD_0LG1LD_1LE1RD_1LA0RF_0LC0RB_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RG1RD_1RE1LD_1RA0LF_0RC0LB_0RF1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6469_09 : ~halts (TM_from_str "1RB---_1RC0RF_1LD1RD_0RB0LE_1LC0LC_1RA0RG_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD1LD_0LB0RE_1RC0RC_1LA0LG_1LD0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6469_10 : ~halts (TM_from_str "1RB---_1RC1RG_1LD0RC_0LG0LE_1LD0LF_0RA1RB_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LG_1RD0LC_0RG0RE_1RD0RF_0LA1LB_0RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6469_11 : ~halts (TM_from_str "1RB0LA_1RC0LD_1LD1RF_0RC1LE_1LD1LB_0RG0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RD_1RD1LF_0LC1RE_1RD1RB_0LG0LA_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6469_12 : ~halts (TM_from_str "1RB0LB_1RC1RG_1LD1LF_1RB0LE_0LC1RE_0LA0RB_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC1LG_1RD1RF_1LB0RE_0RC1LE_0RA0LB_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6469_13 : ~halts (TM_from_str "1RB0LC_0RC0RG_0LD0RG_1LE0LF_0RB0LF_1LA1LG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC0LG_0RD0LG_1RE0RF_0LB0RF_1RA1RG_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6469_14 : ~halts (TM_from_str "1RB0LC_1LC1RB_1RF1LD_0LE1LA_1LA1RF_0RG1LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1LF1RD_0RE1RA_1RA1LF_0LG1RA_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6469_15 : ~halts (TM_from_str "1RB0LD_0RC1LF_1RD---_1LD0LE_0LE1RF_0RA0RG_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1RF_1LD---_1RD0RE_0RE1LF_0LA0LG_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6469_16 : ~halts (TM_from_str "1RB0LD_1LC0LC_0RE1LD_1RE0LB_1LF0RC_0LA0LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RC_0LE1RD_1LE0RB_1RF0LC_0RA0RG_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6469_17 : ~halts (TM_from_str "1RB0LD_1LC0RF_0LG1LD_0LE0RA_0RA1LB_0RA1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_0RG1RD_0RE0LA_0LA1RB_0LA1LF_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6469_18 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RG_1LF0LE_1RE1RB_1LF1LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LG_1RF0RE_1LE1LB_1RF1RD_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6469_19 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE1LA_1RC0LF_0LA1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE1RA_1LC0RF_0RA1RG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6469_20 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA1LE_0RA1LD_1LG1LF_1RD1LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RA1RE_0LA1RD_1RG1RF_1LD1RC_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6469_21 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA1RF_1RB0LE_0LC1LD_0RG---_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RA1LF_1LB0RE_0RC1RD_0LG---_0LA1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6469_22 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA1RF_1RB0LE_0LC1LD_0RG---_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RA1LF_1LB0RE_0RC1RD_0LG---_0LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6469_23 : ~halts (TM_from_str "1RB0LE_0RC1LB_0LD1RF_1LE---_0LF0RB_0RB1LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1RB_0RD1LF_1RE---_0RF0LB_0LB1RG_0RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6469_24 : ~halts (TM_from_str "1RB0LE_0RC1RB_1RD1RG_1LA1RF_0LD0RA_0LA1RF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LB_1LD1LG_1RA1LF_0RD0LA_0RA1LF_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
