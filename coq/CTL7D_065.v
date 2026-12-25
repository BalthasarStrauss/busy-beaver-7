(* CTL7D_065.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 65) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_065_00 : ~halts (TM_from_str "1RB0LE_1LC0LD_1RA0LD_0LE1LB_0LC1RF_0RE0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RD_1LA0RD_0RE1RB_0RC1LF_0LE0LG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_065_01 : ~halts (TM_from_str "1RB0LE_1LC0LD_1RA1RD_0LE1LB_0LC1RF_0RE1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RD_1LA1LD_0RE1RB_0RC1LF_0LE1LG_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_065_02 : ~halts (TM_from_str "1RB0LE_1LC0LF_---1LD_1LE0RF_1LF1RE_1RD1LG_0RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RF_---1RD_1RE0LF_1RF1LE_1LD1RG_0LA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_065_03 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RA0LD_0RE0LG_0RB1RF_1RA---_0LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1LA0RD_0LE0RG_0LB1LF_1LA---_0RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_065_04 : ~halts (TM_from_str "1RB0LE_1LC1LF_---0RD_1LB1RE_1LA0RF_0RG0LA_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RF_---0LD_1RB1LE_1RA0LF_0LG0RA_1RD0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_065_05 : ~halts (TM_from_str "1RB0LE_1LC1RD_---1LA_0RG1RB_1RG0LF_1LA1LF_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LD_---1RA_0LG1LB_1LG0RF_1RA1RF_1RB0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_065_06 : ~halts (TM_from_str "1RB0LE_1LC1RE_---0RD_1LA1RD_0RF0LG_1LG1RC_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_---0LD_1RA1LD_0LF0RG_1RG1LC_1RD0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_065_07 : ~halts (TM_from_str "1RB0LE_1LC1RE_0RB1LD_0LC0LB_0RA1RF_1RG0RD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_0LB1RD_0RC0RB_0LA1LF_1LG0LD_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_065_08 : ~halts (TM_from_str "1RB0LE_1LC1RE_0RB1LD_0LC0LB_0RA1RF_1RG0RD_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_0LB1RD_0RC0RB_0LA1LF_1LG0LD_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_065_09 : ~halts (TM_from_str "1RB0LE_1LC1RE_0RB1LD_0LC0LB_0RA1RF_1RG1LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_0LB1RD_0RC0RB_0LA1LF_1LG1RA_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_065_10 : ~halts (TM_from_str "1RB0LE_1LC1RE_1LE1RD_0RB0RC_1LF0RC_0LA1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LE_1RE1LD_0LB0LC_1RF0LC_0RA1RG_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_065_11 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LA0LD_1LE1RF_1RE0LB_0RB0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_0RA0RD_1RE1LF_1LE0RB_0LB0LG_1LA---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_065_12 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LA1LD_0RA---_1LA0LG_1RG1RD_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_0RA1RD_0LA---_1RA0RG_1LG1LD_0LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_065_13 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RC1RD_1LA0LE_0LB1LD_0LF1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1LC1LD_1RA0RE_0RB1RD_0RF1LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_065_14 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RE0LD_0LC0LB_1RA0RG_0RA0RE_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1LE0RD_0RC0RB_1LA0LG_0LA0LE_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_065_15 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RE0LD_0LC0LB_1RA1RG_0RA0RE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1LE0RD_0RC0RB_1LA1LG_0LA0LE_0RF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_065_16 : ~halts (TM_from_str "1RB0LE_1LC1RG_0RA1LD_1RE1RE_1LA0RF_0LB1RD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_0LA1RD_1LE1LE_1RA0LF_0RB1LD_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_065_17 : ~halts (TM_from_str "1RB0LE_1LC1RG_0RF0LD_1LE0RG_1LC1LG_---1RG_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_0LF0RD_1RE0LG_1RC1RG_---1LG_0LA0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_065_18 : ~halts (TM_from_str "1RB0LE_1LC1RG_1LA1LD_0RA1RG_1LF---_1LC1LF_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1RA1RD_0LA1LG_1RF---_1RC1RF_1RD0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_065_19 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RD0LB_0RE0LD_0RF1RB_1RA---_0RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1LD0RB_0LE0RD_0LF1LB_1LA---_0LE1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_065_20 : ~halts (TM_from_str "1RB0LE_1LC1RG_1RE0LD_0LC0LB_1RF0RC_0RD1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1LE0RD_0RC0RB_1LF0LC_0LD1LG_0LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_065_21 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RD_0LE0LC_0LF0LC_1RF0RG_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD1LD_0RE0RC_0RF0RC_1LF0LG_0LC0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_065_22 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RD_0LE0LE_0LF0LC_1RF0RG_0RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD1LD_0RE0RE_0RF0RC_1LF0LG_0LC0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_065_23 : ~halts (TM_from_str "1RB0LE_1RC---_1RD0RF_1LA1LD_0LA1LE_0RG1RF_1RF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1LD0LF_1RA1RD_0RA1RE_0LG1LF_1LF1LD") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_065_24 : ~halts (TM_from_str "1RB0LE_1RC0LA_0RD0RB_1LE0RD_1RF0LG_---1LE_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_0LD0LB_1RE0LD_1LF0RG_---1RE_1RB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
