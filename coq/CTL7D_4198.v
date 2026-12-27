(* CTL7D_4198.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4198) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4198_00 : ~halts (TM_from_str "1RB0LD_0RC1RE_0RD1LF_1LA1LD_1LA1RF_0RG1RB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_0LD1RF_1RA1RD_1RA1LF_0LG1LB_---1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4198_01 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LB1LD_1LA1LC_0RF1RG_---0RC_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RB1RD_1RA1RC_0LF1LG_---0LC_1LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4198_02 : ~halts (TM_from_str "1RB0LD_0RC1RE_1LD---_1LA0LA_0LF0RG_1RG0RA_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_0LC1LE_1RD---_1RA0RA_0RF0LG_1LG0LA_0RB0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4198_03 : ~halts (TM_from_str "1RB0LD_1LC---_1RE1LD_0LC0LA_0RF0RG_1RB1RE_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_1LE1RD_0RC0RA_0LF0LG_1LB1LE_0RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4198_04 : ~halts (TM_from_str "1RB0LD_1LC---_1RG0LD_1RE0LE_0RF1LA_1LC0RG_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_1LG0RD_1LE0RE_0LF1RA_1RC0LG_0RD1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4198_05 : ~halts (TM_from_str "1RB0LD_1LC0LF_1RC1RD_1LG0LE_---0RF_0RB1RA_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RF_1LC1LD_1RG0RE_---0LF_0LB1LA_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4198_06 : ~halts (TM_from_str "1RB0LD_1LC0RA_0LA1RD_1LA1LE_0LG1RF_0RC1RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_0RA1LD_1RA1RE_0RG1LF_0LC1LE_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4198_07 : ~halts (TM_from_str "1RB0LD_1LC0RA_1LE0RD_1LA0RB_1LF---_1LG0LB_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_1RE0LD_1RA0LB_1RF---_1RG0RB_0RD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4198_08 : ~halts (TM_from_str "1RB0LD_1LC0RA_1RD0LC_1LA0RE_1LF1RG_1LB0RC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_1LD0RC_1RA0LE_1RF1LG_1RB0LC_---0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4198_09 : ~halts (TM_from_str "1RB0LD_1LC0RD_1LE0RB_0RB1LG_1LF0LB_1RD---_0LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LD_1RE0LB_0LB1RG_1RF0RB_1LD---_0RF0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4198_10 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LA1RD_1LB0RE_1LF0RC_1LG---_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_0RA1LD_1RB0LE_1RF0LC_1RG---_0LA0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4198_11 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LD0LB_1RE1LF_0RA1RG_0LG---_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_0RD0RB_1LE1RF_0LA1LG_0RG---_0RC1RG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4198_12 : ~halts (TM_from_str "1RB0LD_1LC0RE_0LF1LD_1LA0RB_1RB1RF_1LE1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_0RF1RD_1RA0LB_1LB1LF_1RE1RG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4198_13 : ~halts (TM_from_str "1RB0LD_1LC1LE_1RD0LB_0RG0LE_0LC0RF_1RC---_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1RE_1LD0RB_0LG0RE_0RC0LF_1LC---_1LA1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4198_14 : ~halts (TM_from_str "1RB0LD_1LC1RB_---1LA_0LG1LE_1LF0LD_0RG1LB_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_---1RA_0RG1RE_1RF0RD_0LG1RB_1LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4198_15 : ~halts (TM_from_str "1RB0LD_1LC1RB_1RF1LA_1LB1LE_0LB0LC_1RG0RC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_1LF1RA_1RB1RE_0RB0RC_1LG0LC_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4198_16 : ~halts (TM_from_str "1RB0LD_1LC1RE_0RB1LD_1LE1LF_1RB1LA_1RG1LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LE_0LB1RD_1RE1RF_1LB1RA_1LG1RC_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4198_17 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LD0LB_1RE0RG_0RA---_1LA0RD_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LF_0RD0RB_1LE0LG_0LA---_1RA0LD_1RB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4198_18 : ~halts (TM_from_str "1RB0LD_1LC1RG_1LE1RA_---0RC_0LF1LE_1RG0LG_0RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LG_1RE1LA_---0LC_0RF1RE_1LG0RG_0LB0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4198_19 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LD1RC_1LF1LE_1RF1LA_---1RG_1LC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_1RD1LC_1RF1RE_1LF1RA_---1LG_1RC0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4198_20 : ~halts (TM_from_str "1RB0LD_1RC0LF_0LD0RA_1LG1LE_1RG1LA_1RA0LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_0RD0LA_1RG1RE_1LG1RA_1LA0RB_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4198_21 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RG_0RE0LB_1RF1RA_---1RD_1RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA0LG_0LE0RB_1LF1LA_---1LD_1LB0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4198_22 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LA0RF_1LA0LE_1LD1LD_1RG---_0RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_0RA0LF_1RA0RE_1RD1RD_1LG---_0LD1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4198_23 : ~halts (TM_from_str "1RB0LD_1RC0RA_0LD0RB_1LE1LD_1LF0LC_0LG0LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_0RD0LB_1RE1RD_1RF0RC_0RG0RE_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4198_24 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD0RE_1LA0LA_1RF---_0LF1RG_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD0LE_1RA0RA_1LF---_0RF1LG_1RA1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
