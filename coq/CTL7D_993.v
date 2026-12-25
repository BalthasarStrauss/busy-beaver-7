(* CTL7D_993.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 993) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_993_00 : ~halts (TM_from_str "1RB1LC_1RC1RD_1LD1LG_0RB1LE_0LC1RF_---0LG_0LF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LD_1RD1RG_0LB1RE_0RC1LF_---0RG_0RF1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_993_01 : ~halts (TM_from_str "1RB1LC_1RC1RD_1LD1RE_1LA0LC_0RF1RG_0RD1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LD_1RD1LE_1RA0RC_0LF1LG_0LD1LD_---1LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_993_02 : ~halts (TM_from_str "1RB1LC_1RC1RD_1LD1RE_1LA1RD_0RG1LF_1LA0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LD_1RD1LE_1RA1LD_0LG1RF_1RA0RA_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_993_03 : ~halts (TM_from_str "1RB1LC_1RC1RE_0LD1LA_0RA0LC_1RF0RG_1RB---_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_0RD1RA_0LA0RC_1LF0LG_1LB---_1RD1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_993_04 : ~halts (TM_from_str "1RB1LC_1RC1RE_0LD1LG_1LA1LD_0RF1RF_1RD1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_0RD1RG_1RA1RD_0LF1LF_1LD1LE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_993_05 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LA0LD_1LC0LF_---1LF_0RA1RG_0RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RA0RD_1RC0RF_---1RF_0LA1LG_0LB1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_993_06 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LA0LD_1LC0LF_---1RB_0RA1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RA0RD_1RC0RF_---1LB_0LA1LG_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_993_07 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LA0LD_1RA0LC_1RG1RF_0RD0RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RA0RD_1LA0RC_1LG1LF_0LD0LE_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_993_08 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LA0LD_1RA0LC_1RG1RF_0RD0RE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RA0RD_1LA0RC_1LG1LF_0LD0LE_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_993_09 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD0RA_1LF0LC_1LC0LC_1RB1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RD0LA_1RF0RC_1RC0RC_1LB1RG_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_993_10 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD0RB_0LA1LE_0LF0RC_1LA1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RD0LB_0RA1RE_0RF0LC_1RA1RG_1RB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_993_11 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD1LB_1RF0LC_1LC0RF_1RG1RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RD1RB_1LF0RC_1RC0LF_1LG1LB_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_993_12 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD1LB_1RF0LC_1LE0RF_1RG1RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RD1RB_1LF0RC_1RE0LF_1LG1LB_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_993_13 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD1RF_1LA0RA_1RG0RF_1RA0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RD1LF_1RA0LA_1LG0LF_1LA0RF_0LA---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_993_14 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD1RF_1LA1LD_1RG0RF_1RA0LF_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LE_1RD1LF_1RA1RD_1LG0LF_1LA0RF_0LA---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_993_15 : ~halts (TM_from_str "1RB1LC_1RC1RF_0LA0RD_0RG0LE_1LA1RG_1RD---_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_0RA0LD_0LG0RE_1RA1LG_1LD---_1LA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_993_16 : ~halts (TM_from_str "1RB1LC_1RC1RF_0RD0RB_0LE1LE_0LA0LG_1LD1RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_0LD0LB_0RE1RE_0RA0RG_1RD1LB_---1RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_993_17 : ~halts (TM_from_str "1RB1LC_1RC1RF_0RD1LE_1LB1LF_1LC1LF_1RG0LC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_0LD1RE_1RB1RF_1RC1RF_1LG0RC_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_993_18 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LA0LD_0RE1LA_0LC---_0RG0RD_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1RA0RD_0LE1RA_0RC---_0LG0LD_1RC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_993_19 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LA0LD_0RE1LE_0LC---_0RG0RB_0LB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1RA0RD_0LE1RE_0RC---_0LG0LB_0RB1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_993_20 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LA0LD_1RE1LA_0LD---_0RG0RD_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1RA0RD_1LE1RA_0RD---_0LG0LD_1RC0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_993_21 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LA1LD_0LE1RG_0LC1LD_0RA0RB_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1RA1RD_0RE1LG_0RC1RD_0LA0LB_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_993_22 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LD0LG_1RE1LA_---0RB_0RC1RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1RD0RG_1LE1RA_---0LB_0LC1LB_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_993_23 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LD0RC_1LE1RD_1LA0LE_1RG1RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1RD0LC_1RE1LD_1RA0RE_1LG1LC_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_993_24 : ~halts (TM_from_str "1RB1LC_1RC1RF_1LD1LG_---1LE_0RF0LE_0LB0RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1RD1RG_---1RE_0LF0RE_0RB0LG_0LA1LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
