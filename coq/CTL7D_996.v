(* CTL7D_996.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 996) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_996_00 : ~halts (TM_from_str "1RB1LD_0LC0RC_1RF0LD_1RE1LA_1RB0LG_0RE1RD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LC_1LF0RD_1LE1RA_1LB0RG_0LE1LD_---1RC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_996_01 : ~halts (TM_from_str "1RB1LD_0LC0RD_---0LD_0LE1LE_1RF1LA_1LD1RG_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LD_---0RD_0RE1RE_1LF1RA_1RD1LG_0LB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_996_02 : ~halts (TM_from_str "1RB1LD_0LC0RD_0LD1LA_1RE0LA_0RF1RD_0LC0RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LD_0RD1RA_1LE0RA_0LF1LD_0RC0LG_0LC---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_996_03 : ~halts (TM_from_str "1RB1LD_0LC0RD_1LA0LB_1RE1LD_1RC1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LD_1RA0RB_1LE1RD_1LC1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_996_04 : ~halts (TM_from_str "1RB1LD_0LC0RD_1RB1LC_1RE1LB_0LF1RF_0RG1RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LD_1LB1RC_1LE1RB_0RF1LF_0LG1LA_---0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_996_05 : ~halts (TM_from_str "1RB1LD_0LC0RE_0LD1LB_1RD0RA_1RG1RF_1LC1LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LE_0RD1RB_1LD0LA_1LG1LF_1RC1RD_---0RA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_996_06 : ~halts (TM_from_str "1RB1LD_0LC0RE_1RA1LC_0LF0LC_1LD0RF_1RG1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LE_1LA1RC_0RF0RC_1RD0LF_1LG1RF_---1LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_996_07 : ~halts (TM_from_str "1RB1LD_0LC0RE_1RB0LD_1LC0LC_1RF0RG_0RA0RF_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LE_1LB0RD_1RC0RC_1LF0LG_0LA0LF_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_996_08 : ~halts (TM_from_str "1RB1LD_0LC0RE_1RB0LD_1LC0LC_1RF1RG_0RA0RF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LE_1LB0RD_1RC0RC_1LF1LG_0LA0LF_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_996_09 : ~halts (TM_from_str "1RB1LD_0LC0RF_---0LD_1RA1LE_1LA1LG_0RC1RG_1LG0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LF_---0RD_1LA1RE_1RA1RG_0LC1LG_1RG0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_996_10 : ~halts (TM_from_str "1RB1LD_0LC0RF_---0LD_1RA1LE_1LA1LG_0RC1RG_1RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LF_---0RD_1LA1RE_1RA1RG_0LC1LG_1LD0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_996_11 : ~halts (TM_from_str "1RB1LD_0LC0RF_---0RD_1LE0LB_0LF0RA_1RG0LG_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LF_---0LD_1RE0RB_0RF0LA_1LG0RG_1LD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_996_12 : ~halts (TM_from_str "1RB1LD_0LC0RF_---1LD_0LE1LE_1LA0RG_0RD1RF_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LF_---1RD_0RE1RE_1RA0LG_0LD1LF_0RD1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_996_13 : ~halts (TM_from_str "1RB1LD_0LC0RF_---1LD_0LE1LG_0RF0LE_1LA1RF_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LF_---1RD_0RE1RG_0LF0RE_1RA1LF_0RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_996_14 : ~halts (TM_from_str "1RB1LD_0LC0RF_---1LD_0LE1LG_0RF0LE_1LA1RF_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LF_---1RD_0RE1RG_0LF0RE_1RA1LF_1RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_996_15 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA0LD_1RE1LC_1LD1RB_---1RG_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LF_1RA0RD_1LE1RC_1RD1LB_---1LG_1LE1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_996_16 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LA1RD_0LE0RB_1LB0RE_0RD1LG_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LF_1RA1LD_0RE0LB_1RB0LE_0LD1RG_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_996_17 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LD1LC_1RE0LA_---0RA_1RA1RG_1RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LF_1RD1RC_1LE0RA_---0LA_1LA1LG_1LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_996_18 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LD1LC_1RE0LA_0LG0RA_0RG0RD_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LF_1RD1RC_1LE0RA_0RG0LA_0LG0LD_---0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_996_19 : ~halts (TM_from_str "1RB1LD_0LC0RF_1LE1RD_0RE0LE_1RC0LF_1RG0LE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LF_1RE1LD_0LE0RE_1LC0RF_1LG0RE_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_996_20 : ~halts (TM_from_str "1RB1LD_0LC0RF_1RA1LC_---0LE_0RA0LA_1RG0LC_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LF_1LA1RC_---0RE_0LA0RA_1LG0RC_1RE0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_996_21 : ~halts (TM_from_str "1RB1LD_0LC0RF_1RE0LD_0LC1LA_1LD---_1RG1RF_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LF_1LE0RD_0RC1RA_1RD---_1LG1LF_1LC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_996_22 : ~halts (TM_from_str "1RB1LD_0LC0RG_1LF0RD_1RE0LF_1RC0LE_1LA1LA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LG_1RF0LD_1LE0RF_1LC0RE_1RA1RA_---1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_996_23 : ~halts (TM_from_str "1RB1LD_0LC0RG_1RA1RD_1LE0LA_---0LF_1LA0LA_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LG_1LA1LD_1RE0RA_---0RF_1RA0RA_1LB1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_996_24 : ~halts (TM_from_str "1RB1LD_0LC0RG_1RG1RD_1LE0LA_---0LF_1LA0LA_1RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LG_1LG1LD_1RE0RA_---0RF_1RA0RA_1LB1LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
