(* CTL7D_3076.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3076) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3076_00 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_1LE1LG_0RF---_1RA1LB_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_1RE1RG_0LF---_1LA1RB_1RG0LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3076_01 : ~halts (TM_from_str "1RB0RA_0LC0LB_0RF1LD_1LE1LG_1LB---_1RA---_1RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RB_0LF1RD_1RE1RG_1RB---_1LA---_1LC1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3076_02 : ~halts (TM_from_str "1RB0RA_0LC0LF_0RE1LD_0LB1LG_1RA---_1RC0LB_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RF_0LE1RD_0RB1RG_1LA---_1LC0RB_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3076_03 : ~halts (TM_from_str "1RB0RA_0LC0LF_0RF0LD_0LE0RG_1RF---_1RA1LG_1LG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RF_0LF0RD_0RE0LG_1LF---_1LA1RG_1RG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3076_04 : ~halts (TM_from_str "1RB0RA_0LC0RF_1RA1LD_0LB0LE_1LB0RG_1RE1LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LF_1LA1RD_0RB0RE_1RB0LG_1LE1RD_0LC---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3076_05 : ~halts (TM_from_str "1RB0RA_0RC0LC_1LD1RA_1LE1RD_1RG0LF_1LB0LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RC_1RD1LA_1RE1LD_1LG0RF_1RB0RE_1LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3076_06 : ~halts (TM_from_str "1RB0RA_0RC0LE_1LD1RG_1LE0LE_0RF0LB_1LC1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RE_1RD1LG_1RE0RE_0LF0RB_1RC1LF_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3076_07 : ~halts (TM_from_str "1RB0RA_0RC1RG_1LD1LC_0LE1LA_0LG1LF_0LC---_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC1LG_1RD1RC_0RE1RA_0RG1RF_0RC---_1RA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3076_08 : ~halts (TM_from_str "1RB0RA_1LC0RA_0RF0LD_1LE1LG_0LC1RC_1LB1LA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_0LF0RD_1RE1RG_0RC1LC_1RB1RA_1RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3076_09 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LA0LD_1RA0LC_1RF1RE_1LD0RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_0RA0RD_1LA0RC_1LF1LE_1RD0LG_---1LF") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3076_10 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LA1LD_1RE1LD_1LC0LF_---1LG_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1RA1RD_1LE1RD_1RC0RF_---1RG_1RE0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3076_11 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD0LC_1LE0RB_0LB0LF_1LG0LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1LD0RC_1RE0LB_0RB0RF_1RG0RE_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3076_12 : ~halts (TM_from_str "1RB0RA_1LC1RD_1RC0LB_1RE1LG_1RA1LF_---0LD_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LD_1LC0RB_1LE1RG_1LA1RF_---0RD_1RE0LC") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3076_13 : ~halts (TM_from_str "1RB0RA_1LC1RE_0RC0LD_0LE0LD_0LF0LB_1RF0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LE_0LC0RD_0RE0RD_0RF0RB_1LF0LG_1LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3076_14 : ~halts (TM_from_str "1RB0RA_1LC1RE_1LD0LC_1RA0LC_1RF---_1RG0LB_0RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LE_1RD0RC_1LA0RC_1LF---_1LG0RB_0LD1RG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3076_15 : ~halts (TM_from_str "1RB0RA_1RC0RF_0RD0LE_1RE1LA_1LC0LE_1RA0RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LF_0LD0RE_1LE1RA_1RC0RE_1LA0LG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3076_16 : ~halts (TM_from_str "1RB0RA_1RC0RG_0RD1RG_0RE1RA_1RF---_1LG1LB_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LG_0LD1LG_0LE1LA_1LF---_1RG1RB_1RC0RF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3076_17 : ~halts (TM_from_str "1RB0RA_1RC1RG_1LD1RC_0LG0LE_1LF0LE_0LC---_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC1LG_1RD1LC_0RG0RE_1RF0RE_0RC---_1RA1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3076_18 : ~halts (TM_from_str "1RB0RB_0RC0RE_0LD0RA_1LE1LF_1RC1LD_1RG---_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LE_0RD0LA_1RE1RF_1LC1RD_1LG---_0LC0RG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3076_19 : ~halts (TM_from_str "1RB0RB_1LC0LD_0LA1LA_0LF1RE_0RD1LC_1RC1LG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RD_0RA1RA_0RF1LE_0LD1RC_1LC1RG_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3076_20 : ~halts (TM_from_str "1RB0RB_1LC0LE_0LA1RD_0RB1LE_0RG0LF_1RD0LD_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RE_0RA1LD_0LB1RE_0LG0RF_1LD0RD_1LD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3076_21 : ~halts (TM_from_str "1RB0RB_1LC0LG_1LD0LC_1RA1LE_0RF0LF_1RD1LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0RG_1RD0RC_1LA1RE_0LF0RF_1LD1RD_0LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3076_22 : ~halts (TM_from_str "1RB0RB_1LC0RA_1RA0LD_1LE1LG_1LB0LF_0LG---_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LA_1LA0RD_1RE1RG_1RB0RF_0RG---_1LB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3076_23 : ~halts (TM_from_str "1RB0RB_1LC0RC_1RG0LD_0LE1LC_0LF1LD_1RG---_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LC_1LG0RD_0RE1RC_0RF1RD_1LG---_1RD1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3076_24 : ~halts (TM_from_str "1RB0RB_1LC0RF_0LF0LD_1RE1LD_1RA1LC_0RG1LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC0LF_0RF0RD_1LE1RD_1LA1RC_0LG1RF_---0RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
