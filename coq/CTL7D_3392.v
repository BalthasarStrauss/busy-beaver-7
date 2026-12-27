(* CTL7D_3392.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 3392) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3392_00 : ~halts (TM_from_str "1RB0LF_0RC0RG_0LC1RD_0RE0RG_1LF---_1LA0LA_1LB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LG_0RC1LD_0LE0LG_1RF---_1RA0RA_1RB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3392_01 : ~halts (TM_from_str "1RB0LF_0RC1RF_1RD0LG_1LE0LA_---1LC_0RA1LG_0LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LF_1LD0RG_1RE0RA_---1RC_0LA1RG_0RF1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3392_02 : ~halts (TM_from_str "1RB0LF_0RC1RG_1LD---_0LE1RB_0LD1RF_1LA0LA_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LG_1RD---_0RE1LB_0RD1LF_1RA0RA_1RG0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3392_03 : ~halts (TM_from_str "1RB0LF_1LC---_0LD0RD_1RE1LD_1RG1LA_0RC0LE_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC---_0RD0LD_1LE1RD_1LG1RA_0LC0RE_1RD0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3392_04 : ~halts (TM_from_str "1RB0LF_1LC0LF_0RA0RD_---1RE_0RF1RC_1LG1RG_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RF_0LA0LD_---1LE_0LF1LC_1RG1LG_0RA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3392_05 : ~halts (TM_from_str "1RB0LF_1LC0RA_0RE0LD_1RC---_0LG1RF_1LA0RE_1RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_0LE0RD_1LC---_0RG1LF_1RA0LE_1LE1RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3392_06 : ~halts (TM_from_str "1RB0LF_1LC0RA_1RA0LD_0LE0LG_1LA1LB_1LA0RC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LA_1LA0RD_0RE0RG_1RA1RB_1RA0LC_1LC---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3392_07 : ~halts (TM_from_str "1RB0LF_1LC0RB_0RF0LD_1LE---_0LC0RC_1LG1RB_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_0LF0RD_1RE---_0RC0LC_1RG1LB_1RA0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3392_08 : ~halts (TM_from_str "1RB0LF_1LC0RB_1RD0LC_1LE1RA_1LG1LA_1LC0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1LD0RC_1RE1LA_1RG1RA_1RC0RE_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3392_09 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0LC_0RE1RG_---1LB_1LC1RB_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0RC_0LE1LG_---1RB_1RC1LB_0RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3392_10 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RG0RD_1LE1RE_1LA1RC_0RB1LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1LG0LD_1RE1LE_1RA1LC_0LB1RA_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3392_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD1LD_1LA---_0RB1LA_1LG0LE_1LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD1RD_1RA---_0LB1RA_1RG0RE_1RE1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3392_12 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RE0LD_1LC0LC_1RA0RF_1RE1RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LG_1LE0RD_1RC0RC_1LA0LF_1LE1LE_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3392_13 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LE0LD_1LC1LE_0RA1RF_1RE1RG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0RE0RD_1RC1RE_0LA1LF_1LE1LG_0RC---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3392_14 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LD0LD_1RA0LC_0RF0RD_0LD1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RD0RD_1LA0RC_0LF0LD_0RD1LG_0LD---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3392_15 : ~halts (TM_from_str "1RB0LF_1LC1RE_1LF0RD_0RG1LA_1LF0RC_1LA1LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1RF0LD_0LG1RA_1RF0LC_1RA1RB_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3392_16 : ~halts (TM_from_str "1RB0LF_1LC1RG_---0RD_1LA1LE_1LF0RC_1RE0LA_1RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_---0LD_1RA1RE_1RF0LC_1LE0RA_1LD1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3392_17 : ~halts (TM_from_str "1RB0LF_1LC1RG_---1LD_0RE0LD_1RA1RC_1LA1LF_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LG_---1RD_0LE0RD_1LA1LC_1RA1RF_0LD1LB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3392_18 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB1RF_1LB1LE_1RE0LB_1RG---_1RC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RD_1RB1LF_1RB1RE_1LE0RB_1LG---_1LC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3392_19 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD1RG_0LE---_1LF0RE_1LA0LE_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD1LG_0RE---_1RF0LE_1RA0RE_1LE1LB") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3392_20 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD1RG_1LE---_1LF0LA_1LA1LE_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD1LG_1RE---_1RF0RA_1RA1RE_1LA0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3392_21 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD---_0LE1RE_1RF0RE_1LA0LG_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD---_0RE1LE_1LF0LE_1RA0RG_0RD0RG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3392_22 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0LC_1RE0RD_1LB1RG_1LA0LA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0RC_1LE0LD_1RB1LG_1RA0RA_1RA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_3392_23 : ~halts (TM_from_str "1RB0LF_1RC0RB_1LD0RA_1LA0LE_1LA1LF_1LD1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1RD0LA_1RA0RE_1RA1RF_1RD1RG_1RC---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_3392_24 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RG_0RE0RE_1RF---_1LA0LG_1LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1LD0LG_0LE0LE_1LF---_1RA0RG_1RA0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
