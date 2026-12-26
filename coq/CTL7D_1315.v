(* CTL7D_1315.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1315) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1315_00 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0RA1RE_---0RF_1LF1RG_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0LA1LE_---0LF_1RF1LG_0LA1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1315_01 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0RA1RE_---0RF_1LF1RG_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0LA1LE_---0LF_1RF1LG_0LC1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1315_02 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0RA1RE_---0RF_1LF1RG_1LB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0LA1LE_---0LF_1RF1LG_1RB1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1315_03 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0RA1RE_---0RF_1LF1RG_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0LA1LE_---0LF_1RF1LG_1LB1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1315_04 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0RA1RE_---0RF_1LF1RG_1RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0LA1LE_---0LF_1RF1LG_1LC1LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1315_05 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0RE0RB_0RG1RF_1LA1RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0LE0LB_0LG1LF_1RA1LE_---1RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1315_06 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0RE0RB_0RG1RF_1RA1RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0LE0LB_0LG1LF_1LA1LE_---1RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1315_07 : ~halts (TM_from_str "1RB1RA_1LC0LC_1RD1LB_0RF1RE_---0RF_0RC1RG_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RC_1LD1RB_0LF1LE_---0LF_0LC1LG_1RA1LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1315_08 : ~halts (TM_from_str "1RB1RA_1LC0LD_---0RD_1LF1LE_1LD0LB_1RG0LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_---0LD_1RF1RE_1RD0RB_1LG0RF_1LG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1315_09 : ~halts (TM_from_str "1RB1RA_1LC0LD_---1LD_0LE1LG_1RF1LE_0RA0RD_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_---1RD_0RE1RG_1LF1RE_0LA0LD_0LE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1315_10 : ~halts (TM_from_str "1RB1RA_1LC0LD_---1LD_0LE1LG_1RF1LE_0RA0RD_1RF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_---1RD_0RE1RG_1LF1RE_0LA0LD_1LF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1315_11 : ~halts (TM_from_str "1RB1RA_1LC0LD_---1LD_0LE1LG_1RF1LE_0RA1RF_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_---1RD_0RE1RG_1LF1RE_0LA1LF_1RF0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1315_12 : ~halts (TM_from_str "1RB1RA_1LC0LD_---1LD_1LE1LG_1RF0LE_1RF0RA_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_---1RD_1RE1RG_1LF0RE_1LF0LA_1RD0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1315_13 : ~halts (TM_from_str "1RB1RA_1LC0LD_0RA1LB_1LB0RE_1RF0RG_1RD0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_0LA1RB_1RB0LE_1LF0LG_1LD0RA_---1RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1315_14 : ~halts (TM_from_str "1RB1RA_1LC0LD_0RA1LB_1LB0RE_1RF1RG_1RD0LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_0LA1RB_1RB0LE_1LF1LG_1LD0RG_---1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1315_15 : ~halts (TM_from_str "1RB1RA_1LC0LD_1RE1LD_1LB0LE_1RF0RA_0RG---_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RD_1LE1RD_1RB0RE_1LF0LA_0LG---_0LB1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1315_16 : ~halts (TM_from_str "1RB1RA_1LC0LE_---0LD_0LE0LG_0RE0RF_1RA0LC_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_---0RD_0RE0RG_0LE0LF_1LA0RC_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1315_17 : ~halts (TM_from_str "1RB1RA_1LC0LE_---0LD_0RE0LF_0RA0RG_1LD0LG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_---0RD_0LE0RF_0LA0LG_1RD0RG_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1315_18 : ~halts (TM_from_str "1RB1RA_1LC0LE_---0LD_0RE0LF_0RD0RG_1LD0LG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_---0RD_0LE0RF_0LD0LG_1RD0RG_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1315_19 : ~halts (TM_from_str "1RB1RA_1LC0LE_---0LD_0RE0LF_0RF0RG_1LD0LG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_---0RD_0LE0RF_0LF0LG_1RD0RG_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1315_20 : ~halts (TM_from_str "1RB1RA_1LC0LE_---0LD_0RE0LF_1RD0RG_1LD0LG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_---0RD_0LE0RF_1LD0LG_1RD0RG_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1315_21 : ~halts (TM_from_str "1RB1RA_1LC0LE_---0LD_0RE0LG_0LF0RF_1RA0LC_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_---0RD_0LE0RG_0RF0LF_1LA0RC_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1315_22 : ~halts (TM_from_str "1RB1RA_1LC0LE_---0LD_0RE0LG_0RE0RF_1RA0LC_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_---0RD_0LE0RG_0LE0LF_1LA0RC_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1315_23 : ~halts (TM_from_str "1RB1RA_1LC0LE_---0LD_0RE0LG_1RE0RF_1RA0LC_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_---0RD_0LE0RG_1LE0LF_1LA0RC_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1315_24 : ~halts (TM_from_str "1RB1RA_1LC0LE_---0LD_1RE0LF_0RD0RG_1LD0LG_1RA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RE_---0RD_1LE0RF_0LD0LG_1RD0RG_1LA0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
