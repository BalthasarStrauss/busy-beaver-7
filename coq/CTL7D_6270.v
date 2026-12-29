(* CTL7D_6270.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6270) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6270_00 : ~halts (TM_from_str "1RB---_0LB1LC_0LD0RE_0RE1LF_1RB1RD_0LG0LA_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RB1RC_0RD0LE_0LE1RF_1LB1LD_0RG0RA_1LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6270_01 : ~halts (TM_from_str "1RB---_0LC0RC_0RD1LA_1RE0RB_1LF0RE_1LG1LB_0LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LC_0LD1RA_1LE0LB_1RF0LE_1RG1RB_0RF1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6270_02 : ~halts (TM_from_str "1RB---_0LC0RE_0RF0LD_1LE1LA_1RF0LB_0LG0RE_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LE_0LF0RD_1RE1RA_1LF0RB_0RG0LE_1RC1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6270_03 : ~halts (TM_from_str "1RB---_0LC0RF_0RF1LD_0LE0LB_0RA1LC_1RE1RG_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC0LF_0LF1RD_0RE0RB_0LA1RC_1LE1LG_1LF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6270_04 : ~halts (TM_from_str "1RB---_0RC---_1LD1RF_0LE0LD_0RB1LF_1RC0RG_0RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC---_1RD1LF_0RE0RD_0LB1RF_1LC0LG_0LA1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6270_05 : ~halts (TM_from_str "1RB---_0RC0LB_1RD1RC_1RE0RF_1LB1LE_1LE0RG_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RB_1LD1LC_1LE0LF_1RB1RE_1RE0LG_1LA0LG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6270_06 : ~halts (TM_from_str "1RB---_0RC0LF_1RD0RG_0LE0RC_1LB1RE_1LG0LA_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RF_1LD0LG_0RE0LC_1RB1LE_1RG0RA_0LF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6270_07 : ~halts (TM_from_str "1RB---_0RC0RB_0RD0LG_1LE0RF_0LE1RD_1LA0RE_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD0RG_1RE0LF_0RE1LD_1RA0LE_1RG0RF") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6270_08 : ~halts (TM_from_str "1RB---_0RC0RB_0RD0LG_1LE1LF_0LE1RB_1LA1RE_1LG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LB_0LD0RG_1RE1RF_0RE1LB_1RA1LE_1RG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6270_09 : ~halts (TM_from_str "1RB---_0RC1RE_0LD0RA_1LB0LF_0LC1LD_1LG1LE_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1LE_0RD0LA_1RB0RF_0RC1RD_1RG1RE_1LC0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6270_10 : ~halts (TM_from_str "1RB---_1LB0LC_1RD0LG_1RE0LB_1LC0RF_0RD0RF_1LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0RC_1LD0RG_1LE0RB_1RC0LF_0LD0LF_1RA0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6270_11 : ~halts (TM_from_str "1RB---_1LC0LF_0LC1RD_0RE0RD_0RB0LG_0LA0RF_1LG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0RF_0RC1LD_0LE0LD_0LB0RG_0RA0LF_1RG0RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6270_12 : ~halts (TM_from_str "1RB---_1LC0RD_1LE0LD_0RB1LF_1LF0LG_1RB0LC_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RE0RD_0LB1RF_1RF0RG_1LB0RC_0LG0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6270_13 : ~halts (TM_from_str "1RB---_1LC0RF_0LC1RD_0RE0RD_0RB0LG_1LF0RC_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LF_0RC1LD_0LE0LD_0LB0RG_1RF0LC_1RG0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6270_14 : ~halts (TM_from_str "1RB---_1LC1RE_1LD1RD_1LF0RE_0RB0RE_0LG0LA_0LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1RD1LD_1RF0LE_0LB0LE_0RG0RA_0RD0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6270_15 : ~halts (TM_from_str "1RB---_1RC0LC_1LD0LG_1LD1LE_1RB1RF_0RB0RF_1LA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RC_1RD0RG_1RD1RE_1LB1LF_0LB0LF_1RA1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6270_16 : ~halts (TM_from_str "1RB---_1RC0RB_0RD1LG_0RE0LF_0LF1RA_1LF0LE_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_0LD1RG_0LE0RF_0RF1LA_1RF0RE_1RB0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6270_17 : ~halts (TM_from_str "1RB---_1RC0RF_0LD1LF_0RA1LE_0LC1RF_1LG0RB_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_0RD1RF_0LA1RE_0RC1LF_1RG0LB_0RD0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6270_18 : ~halts (TM_from_str "1RB0LA_0RC1RC_1LD0RC_0RB0LE_1LF---_1LA0LG_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LC_1RD0LC_0LB0RE_1RF---_1RA0RG_0RD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6270_19 : ~halts (TM_from_str "1RB0LA_1LC0RD_1RF0LD_1LA0RE_1RC0LG_1LA1RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LD_1LF0RD_1RA0LE_1LC0RG_1RA1LE_---0LB") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6270_20 : ~halts (TM_from_str "1RB0LB_0LC0RD_0RC1RD_1LE1RF_1LG1LF_1LA0RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LD_0LC1LD_1RE1LF_1RG1RF_1RA0LD_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6270_21 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RF0LD_1LA1LE_1RF---_0LG0RE_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_0LF0RD_1RA1RE_1LF---_0RG0LE_1RC1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6270_22 : ~halts (TM_from_str "1RB0LB_0RC0RB_1RD1LE_1LE1LB_1LG1LF_0LF1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LB_1LD1RE_1RE1RB_1RG1RF_0RF1LA_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6270_23 : ~halts (TM_from_str "1RB0LB_0RC0RE_1LD---_0LD1RA_0RF0LG_0RB1RG_1LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LE_1RD---_0RD1LA_0LF0RG_0LB1LG_1RE1RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6270_24 : ~halts (TM_from_str "1RB0LB_0RC1LA_0RD1LF_0RE1RE_1LB1RD_0LG---_1LF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RA_0LD1RF_0LE1LE_1RB1LD_0RG---_1RF0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
