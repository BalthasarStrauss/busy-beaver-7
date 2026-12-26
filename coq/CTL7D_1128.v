(* CTL7D_1128.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1128) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1128_00 : ~halts (TM_from_str "1RB1LE_1RC0LB_1LD1RE_---1LB_0RF1RF_1LF0RG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RB_1RD1LE_---1RB_0LF1LF_1RF0LG_1RC1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1128_01 : ~halts (TM_from_str "1RB1LE_1RC0LB_1LD1RF_1LB0LA_1RB1LG_0RD0RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RB_1RD1LF_1RB0RA_1LB1RG_0LD0LA_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1128_02 : ~halts (TM_from_str "1RB1LE_1RC0LB_1LD1RG_1LB0LA_0RF1LF_---1LA_0RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RB_1RD1LG_1RB0RA_0LF1RF_---1RA_0LD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1128_03 : ~halts (TM_from_str "1RB1LE_1RC0LB_1RD0LF_0LA0RF_1RG0LC_0LE1LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RB_1LD0RF_0RA0LF_1LG0RC_0RE1RC_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1128_04 : ~halts (TM_from_str "1RB1LE_1RC0LB_1RD0LF_0LA1RG_1RG0LC_0LE1LC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RB_1LD0RF_0RA1LG_1LG0RC_0RE1RC_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1128_05 : ~halts (TM_from_str "1RB1LE_1RC0LB_1RD0RF_1LA0RF_---0LF_0RG1RA_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RB_1LD0LF_1RA0LF_---0RF_0LG1LA_0RB0LA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1128_06 : ~halts (TM_from_str "1RB1LE_1RC0LB_1RD0RG_1LA0RF_0LF0RA_1RC1RA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RB_1LD0LG_1RA0LF_0RF0LA_1LC1LA_0LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1128_07 : ~halts (TM_from_str "1RB1LE_1RC0LB_1RD1LF_1RE1LF_0LF0RG_---1LA_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RB_1LD1RF_1LE1RF_0RF0LG_---1RA_1LA1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1128_08 : ~halts (TM_from_str "1RB1LE_1RC0LB_1RD1RG_1LA0RF_0LF0RA_1RC1RA_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RB_1LD1LG_1RA0LF_0RF0LA_1LC1LA_0RD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1128_09 : ~halts (TM_from_str "1RB1LE_1RC0LC_0LD0LE_---0LA_1RA1LF_1RG1LB_0RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RC_0RD0RE_---0RA_1LA1RF_1LG1RB_0LE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1128_10 : ~halts (TM_from_str "1RB1LE_1RC0LC_0RD1RF_1LE0RA_1LA0LD_1RE0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RC_0LD1LF_1RE0LA_1RA0RD_1LE0LG_---1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1128_11 : ~halts (TM_from_str "1RB1LE_1RC0LC_1LD0LF_1LE1LD_1RF0LC_0RA0LG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RC_1RD0RF_1RE1RD_1LF0RC_0LA0RG_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1128_12 : ~halts (TM_from_str "1RB1LE_1RC0LC_1LD0LG_1LE1LD_1RF0LC_---1RG_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RC_1RD0RG_1RE1RD_1LF0RC_---1LG_0LA0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1128_13 : ~halts (TM_from_str "1RB1LE_1RC0LC_1LD0RA_0LG0LA_0LF---_1LD1LC_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RC_1RD0LA_0RG0RA_0RF---_1RD1RC_0LB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1128_14 : ~halts (TM_from_str "1RB1LE_1RC0LC_1LD0RG_0RA1LD_0LF---_1LA0LC_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RC_1RD0LG_0LA1RD_0RF---_1RA0RC_0LB1LG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1128_15 : ~halts (TM_from_str "1RB1LE_1RC0LC_1LD1RE_1LB1RA_0LB0RF_0RD0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RC_1RD1LE_1RB1LA_0RB0LF_0LD0LG_1LD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1128_16 : ~halts (TM_from_str "1RB1LE_1RC0LC_1LD1RG_1RE0LD_1LF0RC_0LC0LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RC_1RD1LG_1LE0RD_1RF0LC_0RC0RF_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1128_17 : ~halts (TM_from_str "1RB1LE_1RC0LC_1RD0LA_1LA0RF_1LG1LD_1RA0RC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RC_1LD0RA_1RA0LF_1RG1RD_1LA0LC_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1128_18 : ~halts (TM_from_str "1RB1LE_1RC0LC_1RD1LG_1LA0LF_0LF1LF_0LB0RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RC_1LD1RG_1RA0RF_0RF1RF_0RB0LB_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1128_19 : ~halts (TM_from_str "1RB1LE_1RC0LC_1RD1RF_0RE0RG_1LF0LB_0LA0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RC_1LD1LF_0LE0LG_1RF0RB_0RA0LD_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1128_20 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LB0RG_---1LE_0LF1RB_1LC1LG_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RD_1RB0LG_---1RE_0RF1LB_1RC1RG_0RA0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1128_21 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LB1LA_---1LC_0LF1LC_1RF0RG_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RD_1RB1RA_---1RC_0RF1RC_1LF0LG_0LG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1128_22 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LB1LA_0LC1RE_0RD0LF_1RG1LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RD_1RB1RA_0RC1LE_0LD0RF_1LG1RF_---1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1128_23 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LB1RC_0LF1RE_0RC0LG_0RA1LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RD_1RB1LC_0RF1LE_0LC0RG_0LA1RD_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1128_24 : ~halts (TM_from_str "1RB1LE_1RC0LD_1LB1RE_0LA1LD_0LE1RF_0RG1RC_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RD_1RB1LE_0RA1RD_0RE1LF_0LG1LC_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
