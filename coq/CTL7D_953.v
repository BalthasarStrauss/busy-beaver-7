(* CTL7D_953.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 953) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_953_00 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD0LA_---1RE_1LA0LF_1RA1LE_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD0RA_---1LE_1RA0RF_1LA1RE_1LB1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_953_01 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD0LA_---1RE_1LA0LF_1RG1LE_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD0RA_---1LE_1RA0RF_1LG1RE_1LB1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_953_02 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD0LA_1RB0LE_0RF0LE_1RD---_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD0RA_1LB0RE_0LF0RE_1LD---_1LE1RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_953_03 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD0LA_1RE1LE_---1RF_1LD1RB_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD0RA_1LE1RE_---1LF_1RD1LB_1RC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_953_04 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD0LE_0LC0LD_0RF1LA_1LB---_1LE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD0RE_0RC0RD_0LF1RA_1RB---_1RE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_953_05 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD0LE_0LC0LD_1RF1LA_1LE1RF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD0RE_0RC0RD_1LF1RA_1RE1LF_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_953_06 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD0LF_1RE0LD_1LF1RE_1LG1LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD0RF_1LE0RD_1RF1LE_1RG1RA_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_953_07 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD1LA_0RE1RD_1RF---_1RB0LG_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD1RA_0LE1LD_1LF---_1LB0RG_0RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_953_08 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD1LE_1RA1LD_0LF0LA_0RA---_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD1RE_1LA1RD_0RF0RA_0LA---_0RF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_953_09 : ~halts (TM_from_str "1RB1LC_1LA0RG_1RD1LF_1RA1RE_1RG0RC_1RD0LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LG_1LD1RF_1LA1LE_1LG0LC_1LD0RA_---1RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_953_10 : ~halts (TM_from_str "1RB1LC_1LA1LA_0LD1LA_1RE1LC_0RF0RG_---1RE_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RA_0RD1RA_1LE1RC_0LF0LG_---1LE_0RA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_953_11 : ~halts (TM_from_str "1RB1LC_1LA1LA_1RD0LE_0RA0RC_1LC0LF_1LG---_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RA_1LD0RE_0LA0LC_1RC0RF_1RG---_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_953_12 : ~halts (TM_from_str "1RB1LC_1LA1LC_0RD1RE_---0RE_0LF1LE_1RG0LG_0RB1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RC_0LD1LE_---0LE_0RF1RE_1LG0RG_0LB1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_953_13 : ~halts (TM_from_str "1RB1LC_1LA1LD_0LD1LA_1RE1LC_0RF0RG_---1RE_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_0RD1RA_1LE1RC_0LF0LG_---1LE_0RA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_953_14 : ~halts (TM_from_str "1RB1LC_1LA1LD_0RB0LA_0RE1RF_---0LB_1RA1RG_0RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_0LB0RA_0LE1LF_---0RB_1LA1LG_0LD0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_953_15 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LA0LA_1LA1RE_1LF1RF_---0RG_0LE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RA0RA_1RA1LE_1RF1LF_---0LG_0RE1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_953_16 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0LA_---1LE_1RF0RF_1RG1RF_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0RA_---1RE_1LF0LF_1LG1LF_1RC1LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_953_17 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0LA_1LE1RD_1RB0RF_1RG1RE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0RA_1RE1LD_1LB0LF_1LG1LE_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_953_18 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0LE_0RG1RE_1LF0RD_1LA0LB_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0RE_0LG1LE_1RF0LD_1RA0RB_---1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_953_19 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0LF_0RG1RE_1LF0RD_0LD0LB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0RF_0LG1LE_1RF0LD_0RD0RB_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_953_20 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0LG_---0RE_0RF1RE_1LF1LC_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0RG_---0LE_0LF1LE_1RF1RC_0RD0RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_953_21 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0LG_0RG1RE_1LF0RD_---0LB_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0RG_0LG1LE_1RF0LD_---0RB_1RF1RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_953_22 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB1LA_1LG0RE_0RC1RF_1LC0RD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB1RA_1RG0LE_0LC1LF_1RC0LD_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_953_23 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB1LA_1LG0RE_0RE1RF_1LC0RD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB1RA_1RG0LE_0LE1LF_1RC0LD_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_953_24 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB1LE_1LG0RE_0RE1RF_1LC0RD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB1RE_1RG0LE_0LE1LF_1RC0LD_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
