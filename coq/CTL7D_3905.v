(* CTL7D_3905.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3905) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3905_00 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LD0RD_1LA1LE_0RA0LF_0LD1LG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1RD0LD_1RA1RE_0LA0RF_0RD1RG_0RE---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3905_01 : ~halts (TM_from_str "1RB0LD_1RC0RD_1LA0RG_1RA0LE_0LF1LF_0LB1LD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LD_1RA0LG_1LA0RE_0RF1RF_0RB1RD_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3905_02 : ~halts (TM_from_str "1RB0LD_1RC0RE_0LA0LG_0LC1LE_1RF1LA_1LD1RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_0RA0RG_0RC1RE_1LF1RA_1RD1LF_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3905_03 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD0LB_1LA0LA_1RF0RG_0LF1RB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RD0RB_1RA0RA_1LF0LG_0RF1LB_---1LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3905_04 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LD0RF_1LA0LA_1LE1RB_1RE0RG_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RD0LF_1RA0RA_1RE1LB_1LE0LG_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3905_05 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1LG_0LC1LE_1LF0RE_0RA---_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA1RG_0RC1RE_1RF0LE_0LA---_0LE0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3905_06 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA1RE_0LA1LD_1RA1LF_0RG0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RA1LE_0RA1RD_1LA1RF_0LG0RE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3905_07 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LD0RC_1LA0LE_0LG0LD_1RB1RB_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LF_1RD0LC_1RA0RE_0RG0RD_1LB1LB_---1RB") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3905_08 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RF_0LF1LE_0LA0LC_0RA1RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RA0LF_0RF1RE_0RA0RC_0LA1LE_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3905_09 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD0RE_1LA1LE_1LC1LF_0RF0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD0LE_1RA1RE_1RC1RF_0LF0RA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3905_10 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LD0RF_1RE0LA_0LF1RC_1RE1RA_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LG_1RD0LF_1LE0RA_0RF1LC_1LE1LA_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3905_11 : ~halts (TM_from_str "1RB0LD_1RC1LA_1LD0RF_0LA1RE_0LB0RC_1RG---_0RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RA_1RD0LF_0RA1LE_0RB0LC_1LG---_0LB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3905_12 : ~halts (TM_from_str "1RB0LD_1RC1LF_1RD1RG_1RE1LD_1LF0RB_1LB0LA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RF_1LD1LG_1LE1RD_1RF0LB_1RB0RA_---0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3905_13 : ~halts (TM_from_str "1RB0LD_1RC1LG_1LA0RF_---0LE_1RA0LC_0RE1LB_0LC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RG_1RA0LF_---0RE_1LA0RC_0LE1RB_0RC1RB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3905_14 : ~halts (TM_from_str "1RB0LD_1RC1RB_0LA0RB_1LE1RE_1LA1LF_---1LG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_0RA0LB_1RE1LE_1RA1RF_---1RG_0RA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3905_15 : ~halts (TM_from_str "1RB0LD_1RC1RB_1LD1RE_1RA0LA_0LE0RF_0RG---_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LB_1RD1LE_1LA0RA_0RE0LF_0LG---_1RA0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3905_16 : ~halts (TM_from_str "1RB0LD_1RC1RD_1LB1LF_1RF1LE_---0LA_1LG0RB_1RD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LD_1RB1RF_1LF1RE_---0RA_1RG0LB_1LD1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3905_17 : ~halts (TM_from_str "1RB0LD_1RC1RF_1LD1RC_1LA1LE_0LC1LA_---0RG_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1RD1LC_1RA1RE_0RC1RA_---0LG_1LF1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3905_18 : ~halts (TM_from_str "1RB0LD_1RC1RF_1RD1LA_1LA1LE_1LC0RA_1RE0RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LF_1LD1RA_1RA1RE_1RC0LA_1LE0LG_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3905_19 : ~halts (TM_from_str "1RB0LE_0LC0RD_1LA1LB_0RE0LD_1RF0RC_1LC1RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LD_1RA1RB_0LE0RD_1LF0LC_1RC1LG_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3905_20 : ~halts (TM_from_str "1RB0LE_0LC0RF_0RD1LC_0RG1RE_1LA0LC_0LG1RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC0LF_0LD1RC_0LG1LE_1RA0RC_0RG1LD_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3905_21 : ~halts (TM_from_str "1RB0LE_0LC1RC_1RG1LD_1RE1LF_0LF1LE_0RA1LC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LC_1LG1RD_1LE1RF_0RF1RE_0LA1RC_---0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3905_22 : ~halts (TM_from_str "1RB0LE_0LC1RF_1RA1LD_0LE1LC_1LA1LD_1RG0LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LF_1LA1RD_0RE1RC_1RA1RD_1LG0RG_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3905_23 : ~halts (TM_from_str "1RB0LE_0LC1RG_1LA1RD_1RC---_1RF0LE_0RB1LG_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LG_1RA1LD_1LC---_1LF0RE_0LB1RG_1RF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3905_24 : ~halts (TM_from_str "1RB0LE_0RC---_0RD1LF_1RE0LF_0RF1RC_1LG1RA_0LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_0LD1RF_1LE0RF_0LF1LC_1RG1LA_0RC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
