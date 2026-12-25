(* CTL7D_1104.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1104) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1104_00 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LA_0RC1RB_1RF0RA_1LG0LC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RA_0LC1LB_1LF0LA_1RG0RC_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1104_01 : ~halts (TM_from_str "1RB1LC_1LA0RE_1RD0LA_0RF1RB_1LC1RD_---0RG_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1LD0RA_0LF1LB_1RC1LD_---0LG_1RE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1104_02 : ~halts (TM_from_str "1RB1LC_1LA0RG_0LD---_1RE0LG_1RF0LD_0RA0RD_1LE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_0RD---_1LE0RG_1LF0RD_0LA0LD_1RE1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1104_03 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0LA_0LF1RE_1RA0RD_0LG0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0RA_0RF1LE_1LA0LD_0RG0RE_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1104_04 : ~halts (TM_from_str "1RB1LC_1LA1RB_1RD1LE_0RB1RD_---1LF_0LG0LA_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LB_1LD1RE_0LB1LD_---1RF_0RG0RA_0RA1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1104_05 : ~halts (TM_from_str "1RB1LC_1LA1RD_1LA1LF_1RB1RE_0RD1RB_0LG0LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LD_1RA1RF_1LB1LE_0LD1LB_0RG0RA_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1104_06 : ~halts (TM_from_str "1RB1LC_1LA1RE_1LD1LG_1RB0LG_1RA0RF_---0RB_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LE_1RD1RG_1LB0RG_1LA0LF_---0LB_1LC0RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1104_07 : ~halts (TM_from_str "1RB1LC_1LC---_0LF1RD_1LA0RE_1RD0RG_0LA1LF_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC---_0RF1LD_1RA0LE_1LD0LG_0RA1RF_1LA0RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1104_08 : ~halts (TM_from_str "1RB1LC_1LC0LC_1RD0LB_1RG1RE_1LE0RF_1LB1RD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RC_1LD0RB_1LG1LE_1RE0LF_1RB1LD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1104_09 : ~halts (TM_from_str "1RB1LC_1LC0RD_1RE1LA_1LA1RA_1RD1LF_---0LG_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LD_1LE1RA_1RA1LA_1LD1RF_---0RG_0LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1104_10 : ~halts (TM_from_str "1RB1LC_1RC0LC_0RD0RF_1LE0LA_0LE1LD_0RB0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RC_0LD0LF_1RE0RA_0RE1RD_0LB0LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1104_11 : ~halts (TM_from_str "1RB1LC_1RC0RE_1LA1RD_0RF0LA_0RA1RF_1RE0LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LE_1RA1LD_0LF0RA_0LA1LF_1LE0RG_---0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1104_12 : ~halts (TM_from_str "1RB1LC_1RC0RG_0LD0RF_1LF1LE_0RA1LD_1LA0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_0RD0LF_1RF1RE_0LA1RD_1RA0LA_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1104_13 : ~halts (TM_from_str "1RB1LC_1RC0RG_1LD0LG_0RE1LA_0LB1RF_---0RE_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_1RD0RG_0LE1RA_0RB1LF_---0LE_0RA1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1104_14 : ~halts (TM_from_str "1RB1LC_1RC1LF_0RD0RE_1LE0LA_0RB0RG_0LF1LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1RF_0LD0LE_1RE0RA_0LB0LG_0RF1RD_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1104_15 : ~halts (TM_from_str "1RB1LD_0LC0RC_1LA1RC_0LE1LF_0LB0LE_1RD0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LC_1RA1LC_0RE1RF_0RB0RE_1LD0RG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1104_16 : ~halts (TM_from_str "1RB1LD_0LC1LB_0RD1LA_1RE1RG_0LB0RF_---1RC_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1RB_0LD1RA_1LE1LG_0RB0LF_---1LC_0RF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1104_17 : ~halts (TM_from_str "1RB1LD_0LC1RG_1LD1LC_0RE0LF_---1RA_1RD1LD_1RE0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LG_1RD1RC_0LE0RF_---1LA_1LD1RD_1LE0RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1104_18 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LC0LA_0RE0LA_1RG1LF_1LE0RB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_1RC0RA_0LE0RA_1LG1RF_1RE0LB_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1104_19 : ~halts (TM_from_str "1RB1LD_0RC0RF_1LC0LA_1LA0LE_0LA1RE_0RG0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LF_1RC0RA_1RA0RE_0RA1LE_0LG0LA_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1104_20 : ~halts (TM_from_str "1RB1LD_0RC1LE_1LD0RD_1LA0RA_---0LF_0RF0LG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1RE_1RD0LD_1RA0LA_---0RF_0LF0RG_1LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1104_21 : ~halts (TM_from_str "1RB1LD_0RC1RE_0LD1RG_1LA0LD_1RA1RF_1RD0RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_0RD1LG_1RA0RD_1LA1LF_1LD0LF_---0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1104_22 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LC0LD_1LA0LA_0RF0LG_---1RG_1RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1RC0RD_1RA0RA_0LF0RG_---1LG_1LB0LG") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1104_23 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LD0LC_1LA0RC_---0RF_1LG1RF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1RD0RC_1RA0LC_---0LF_1RG1LF_1LG0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1104_24 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LC0RD_1RF0LE_1LF0LG_0LA1RB_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_1RC0LD_1LF0RE_1RF0RG_0RA1LB_1RF---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
