(* CTL7D_1990.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1990) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1990_00 : ~halts (TM_from_str "1RB0LD_1LC0RD_1RE1LA_1RA1RC_0RF0LE_0LD1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LD_1LE1RA_1LA1LC_0LF0RE_0RD1LG_0RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1990_01 : ~halts (TM_from_str "1RB0LD_1LC0RE_---1LD_1LA0LA_1RB1RF_0RG1RB_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_---1RD_1RA0RA_1LB1LF_0LG1LB_0LB1RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1990_02 : ~halts (TM_from_str "1RB0LD_1LC0RE_1LF1RD_1LG0LB_1RC1LA_---0LA_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LE_1RF1LD_1RG0RB_1LC1RA_---0RA_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1990_03 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA0RD_1LB1LE_1LB---_0RD0RG_1RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1RA0LD_1RB1RE_1RB---_0LD0LG_1LA1RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1990_04 : ~halts (TM_from_str "1RB0LD_1LC1RB_1RF1LD_1LE0LC_1RA0RC_0RE0RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LB_1LF1RD_1RE0RC_1LA0LC_0LE0LG_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1990_05 : ~halts (TM_from_str "1RB0LD_1LC1RF_0LD1LC_1RE1LD_0RA0LC_1RG1RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LF_0RD1RC_1LE1RD_0LA0RC_1LG1LA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1990_06 : ~halts (TM_from_str "1RB0LD_1LC1RG_1RF0RA_0LE0RA_0RB1LD_1LA0RC_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC1LG_1LF0LA_0RE0LA_0LB1RD_1RA0LC_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1990_07 : ~halts (TM_from_str "1RB0LD_1RC---_1LD0RE_1LE1LD_1RC1RF_1RA0LG_0LB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RD0LE_1RE1RD_1LC1LF_1LA0RG_0RB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1990_08 : ~halts (TM_from_str "1RB0LD_1RC---_1LD1RF_1RE0LA_1LF1RF_1RG1LF_1RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC---_1RD1LF_1LE0RA_1RF1LF_1LG1RF_1LB0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1990_09 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LD0RE_1RA0LA_1RF1RG_1RB1RC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_1RD0LE_1LA0RA_1LF1LG_1LB1LC_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1990_10 : ~halts (TM_from_str "1RB0LD_1RC0LB_1LD1RC_0LG1LE_1RF1LA_---1RG_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RB_1RD1LC_0RG1RE_1LF1RA_---1LG_1LF0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1990_11 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LD0RE_1RA0LA_1RF1RG_1RB1RC_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_1RD0LE_1LA0RA_1LF1LG_1LB1LC_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1990_12 : ~halts (TM_from_str "1RB0LD_1RC0LF_0LD0RA_1LF1LE_---1LA_1LA0LG_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RF_0RD0LA_1RF1RE_---1RA_1RA0RG_1LA0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1990_13 : ~halts (TM_from_str "1RB0LD_1RC0LG_0LD0RA_0LA1LE_---0RF_1RA1LG_1LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RG_0RD0LA_0RA1RE_---0LF_1LA1RG_1RA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1990_14 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LD0LA_1LF0RE_1RA1RD_0LG1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RG_1RD0RA_1RF0LE_1LA1LD_0RG1RA_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1990_15 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LB---_1RE0LG_0RF0RA_1LG1RE_1LD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RB---_1LE0RG_0LF0LA_1RG1LE_1RD0RD") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1990_16 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1LF_1LA0LE_0LG1LD_0LD0LG_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD1RF_1RA0RE_0RG1RD_0RD0RG_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1990_17 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1RA_1LE0LF_0LG1LB_---0LB_1LB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1LD1LA_1RE0RF_0RG1RB_---0RB_1RB1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1990_18 : ~halts (TM_from_str "1RB0LD_1RC0RB_1RD0RA_1LA1LE_1LG1LF_1RC0LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1LD0LA_1RA1RE_1RG1RF_1LC0RD_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1990_19 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LD1RF_1RE0LA_1LD1LG_0RG---_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LD_1RD1LF_1LE0RA_1RD1RG_0LG---_0LA1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1990_20 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RC_0LF0LE_1RA1LD_1LG0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LC_0RF0RE_1LA1RD_1RG0LE_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1990_21 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0RD_1LA0LD_1RC0RF_0RB0RG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0LD_1RA0RD_1LC0LF_0LB0LG_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1990_22 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_0LC1LE_0RA0LA_0RE1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1LF_0RC1RE_0LA0RA_0LE1LG_0LC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1990_23 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0LE_1LC1LB_0LF0LB_1RG0RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA0RE_1RC1RB_0RF0RB_1LG0LA_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1990_24 : ~halts (TM_from_str "1RB0LD_1RC0RG_0LA1RE_1LA0RE_1LC0RF_0LA1RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_0RA1LE_1RA0LE_1RC0LF_0RA1LD_1LB---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
