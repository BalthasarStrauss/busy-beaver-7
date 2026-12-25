(* CTL7D_460.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 460) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_460_00 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RE_1LD0LE_1LA0LD_0LE0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1LD0LE_1RD0RE_1RA0RD_0RE0RG_0RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_460_01 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RG_0RE0LE_1LF0RF_0LA1LA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1LD0LG_0LE0RE_1RF0LF_0RA1RA_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_460_02 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RG_0RE1RC_1LF0RF_0LA1LA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1LD0LG_0LE1LC_1RF0LF_0RA1RA_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_460_03 : ~halts (TM_from_str "1RB0LF_1RC0RC_0LD0RF_0RE1LE_1LG0LA_1LD1LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_0RD0LF_0LE1RE_1RG0RA_1RD1RA_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_460_04 : ~halts (TM_from_str "1RB0LF_1RC0RC_0LD0RF_1RG1LE_---0LA_1LD1LA_1LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_0RD0LF_1LG1RE_---0RA_1RD1RA_1RF1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_460_05 : ~halts (TM_from_str "1RB0LF_1RC0RC_0RD1RF_1LE0RE_0LA---_1RB0LG_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_0LD1LF_1RE0LE_0RA---_1LB0RG_1RA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_460_06 : ~halts (TM_from_str "1RB0LF_1RC0RC_0RD1RF_1LE0RE_0LA---_1RB0LG_1LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_0LD1LF_1RE0LE_0RA---_1LB0RG_1RA1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_460_07 : ~halts (TM_from_str "1RB0LF_1RC0RC_1LD0RA_1LA0LE_1LA0LB_1LD0LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_1RD0LA_1RA0RE_1RA0RB_1RD0RG_0RC---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_460_08 : ~halts (TM_from_str "1RB0LF_1RC0RC_1LD0RA_1LA0LE_1LA0LB_1LD0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_1RD0LA_1RA0RE_1RA0RB_1RD0RG_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_460_09 : ~halts (TM_from_str "1RB0LF_1RC0RC_1LD0RA_1LA0LE_1LA0LB_1LD0LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_1RD0LA_1RA0RE_1RA0RB_1RD0RG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_460_10 : ~halts (TM_from_str "1RB0LF_1RC0RC_1LD0RG_1LG0LE_1RA1LE_---1RC_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_1RD0LG_1RG0RE_1LA1RE_---1LC_1LF1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_460_11 : ~halts (TM_from_str "1RB0LF_1RC0RC_1LD0RG_1RG0LE_1RA1LE_---1RC_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_1RD0LG_1LG0RE_1LA1RE_---1LC_1LF1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_460_12 : ~halts (TM_from_str "1RB0LF_1RC0RC_1RD0RB_1LE1LF_0LG0LD_1RA0LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_1LD0LB_1RE1RF_0RG0RD_1LA0RF_---1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_460_13 : ~halts (TM_from_str "1RB0LF_1RC0RC_1RD0RF_1LE0RB_0RB1LD_1LA0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_1LD0LF_1RE0LB_0LB1RD_1RA0RG_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_460_14 : ~halts (TM_from_str "1RB0LF_1RC0RC_1RD0RF_1LE0RB_1RE1LD_1LA0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LC_1LD0LF_1RE0LB_1LE1RD_1RA0RG_1RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_460_15 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LD0LB_1RA1RE_1LA---_1RG0LG_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_0RD0RB_1LA1LE_1RA---_1LG0RG_1LC1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_460_16 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LD0LC_1RF1RE_1LC---_0RG0RC_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_0RD0RC_1LF1LE_1RC---_0LG0LC_1LA1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_460_17 : ~halts (TM_from_str "1RB0LF_1RC0RD_0RD1RA_0RE---_1LE0LF_1RG0LG_1RC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_0LD1LA_0LE---_1RE0RF_1LG0RG_1LC1RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_460_18 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LB1RD_0RA1LE_0LD0RC_1LG---_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1RB1LD_0LA1RE_0RD0LC_1RG---_0RA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_460_19 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LD---_0LA0RE_1LA1LE_1LE0LG_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1RD---_0RA0LE_1RA1RE_1RE0RG_1LE1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_460_20 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LD0LB_1RG1RE_---1LF_1LA0LA_1RC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1RD0RB_1LG1LE_---1RF_1RA0RA_1LC1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_460_21 : ~halts (TM_from_str "1RB0LF_1RC0RD_1LD0LE_1RA0LE_0LG0LC_---1LA_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1RD0RE_1LA0RE_0RG0RC_---1RA_1LG1LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_460_22 : ~halts (TM_from_str "1RB0LF_1RC0RD_1RD1LF_1RE0RA_0LC0LD_0LA0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LD_1LD1RF_1LE0LA_0RC0RD_0RA0RG_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_460_23 : ~halts (TM_from_str "1RB0LF_1RC0RE_0LD1LC_0LE1LC_1RF1RE_1LG0RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_0RD1RC_0RE1RC_1LF1LE_1RG0LD_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_460_24 : ~halts (TM_from_str "1RB0LF_1RC0RE_0RD0RF_1RE0LG_1LA1RD_0LB0LE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_0LD0LF_1LE0RG_1RA1LD_0RB0RE_---0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
