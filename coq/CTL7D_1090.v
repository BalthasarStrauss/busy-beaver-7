(* CTL7D_1090.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1090) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1090_00 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RE0LD_1LA0LA_1RB0RF_1RB0LG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1LE0RD_1RA0RA_1LB0LF_1LB0RG_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1090_01 : ~halts (TM_from_str "1RB0LF_1LC0RD_0RD1RC_1LE0RE_0LF1RG_1RA0LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_0LD1LC_1RE0LE_0RF1LG_1LA0RA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1090_02 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_0RE1RG_---1LF_1LC1RB_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RC_0LE1LG_---1RF_1RC1LB_0RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1090_03 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA1LD_1RE1RD_0LF0LA_0RG1LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_0LA1RD_1LE1LD_0RF0RA_0LG1RE_1LC---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1090_04 : ~halts (TM_from_str "1RB0LF_1LC1RA_0LE0LD_0LB0LF_0RA---_1LD0RG_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LA_0RE0RD_0RB0RF_0LA---_1RD0LG_1LF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1090_05 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LA0LD_1RE0LE_0RB0LG_0RE1RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0RA0RD_1LE0RE_0LB0RG_0LE1LE_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1090_06 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LE0LD_1LC0LF_0RA1RF_1RE1RG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0RE0RD_1RC0RF_0LA1LF_1LE1LG_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1090_07 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LD0LD_1RA0LC_0RF0LF_0LD1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RD0RD_1LA0RC_0LF0RF_0RD1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1090_08 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RG_1LE0RF_1RC1LF_1RC0LA_0LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LG_1RE0LF_1LC1RF_1LC0RA_0RE1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1090_09 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB1RF_1RE0LB_1RA---_0RG0RD_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RD_1RB1LF_1LE0RB_1LA---_0LG0LD_0LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1090_10 : ~halts (TM_from_str "1RB0LF_1RC0LF_1RD1RG_0RE0RA_1LF0RA_0LB0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RF_1LD1LG_0LE0LA_1RF0LA_0RB0RA_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1090_11 : ~halts (TM_from_str "1RB0LF_1RC0LG_1LD0RA_0LE1LE_1LB0LD_1LA1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RG_1RD0LA_0RE1RE_1RB0RD_1RA1RF_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1090_12 : ~halts (TM_from_str "1RB0LF_1RC0RA_0LD1LE_0RB1LC_0LF1LF_1RD0LG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0RD1RE_0LB1RC_0RF1RF_1LD0RG_0RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1090_13 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD---_1LE1RG_1LF0LF_1RG0LE_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD---_1RE1LG_1RF0RF_1LG0RE_0LD0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1090_14 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD0LE_0RE0RG_1LF0LD_1LA0LE_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD0RE_0LE0LG_1RF0RD_1RA0RE_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1090_15 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0LG_---0LE_1LC1LF_1LA0LC_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0RG_---0RE_1RC1RF_1RA0RC_1LF0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1090_16 : ~halts (TM_from_str "1RB0LF_1RC0RC_1RD0LF_1LE1RG_1LA0LE_1RA0RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_1LD0RF_1RE1LG_1RA0RE_1LA0LD_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1090_17 : ~halts (TM_from_str "1RB0LF_1RC0RD_0RD1RC_1LE0RE_0LF1RG_1RA0LA_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_0LD1LC_1RE0LE_0RF1LG_1LA0RA_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1090_18 : ~halts (TM_from_str "1RB0LF_1RC0RE_0RD0RG_1LA0LB_0LD0RA_1LD0LF_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_0LD0LG_1RA0RB_0RD0LA_1RD0RF_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1090_19 : ~halts (TM_from_str "1RB0LF_1RC0RF_1RD0RA_1RE1LG_1LF0LC_1LB0LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_1LD0LA_1LE1RG_1RF0RC_1RB0RA_---0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1090_20 : ~halts (TM_from_str "1RB0LF_1RC1LD_0RD---_1LE0RA_1RE1LA_0LA0LG_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RD_0LD---_1RE0LA_1LE1RA_0RA0RG_1RD0LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1090_21 : ~halts (TM_from_str "1RB0LF_1RC1LG_1LD0RA_0RC1LE_0LF1LC_1LB---_1LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_1RD0LA_0LC1RE_0RF1RC_1RB---_1RD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1090_22 : ~halts (TM_from_str "1RB0LF_1RC1LG_1RD1LC_1RE0RE_1LA0RG_---0LB_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RG_1LD1RC_1LE0LE_1RA0LG_---0RB_0RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1090_23 : ~halts (TM_from_str "1RB0LF_1RC1RA_1LD0RG_0RB1RE_1RA1LE_1LE1LA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LA_1RD0LG_0LB1LE_1LA1RE_1RE1RA_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1090_24 : ~halts (TM_from_str "1RB0LG_0LC0LB_1RE1LD_0LB1LA_0RF0RB_1LC1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RB_1LE1RD_0RB1RA_0LF0LB_1RC1LF_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
