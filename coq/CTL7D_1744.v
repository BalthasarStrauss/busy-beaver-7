(* CTL7D_1744.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1744) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1744_00 : ~halts (TM_from_str "1RB0LA_1RC---_1LD1RG_1LE0LD_1RF0LE_1RF0RB_1RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1RD1LG_1RE0RD_1LF0RE_1LF0LB_1LB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1744_01 : ~halts (TM_from_str "1RB0LA_1RC0LE_1RD0RA_1LE0RF_0RG1LA_1RF0RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0RE_1LD0LA_1RE0LF_0LG1RA_1LF0LB_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1744_02 : ~halts (TM_from_str "1RB0LA_1RC0RA_1LD0RG_---0LE_1RF1LE_0RA1LD_0RD0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LA_1RD0LG_---0RE_1LF1RE_0LA1RD_0LD0RE") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1744_03 : ~halts (TM_from_str "1RB0LA_1RC0RE_1LD0LD_1LA1LC_1RF1LE_---1LG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LE_1RD0RD_1RA1RC_1LF1RE_---1RG_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1744_04 : ~halts (TM_from_str "1RB0LA_1RC1LG_1LD0RD_1RF1LE_1RF0LB_---0RA_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RG_1RD0LD_1LF1RE_1LF0RB_---0LA_1LD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1744_05 : ~halts (TM_from_str "1RB0LA_1RC1RG_0RD0RF_1LE0LD_1LF1LA_0RA0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1LG_0LD0LF_1RE0RD_1RF1RA_0LA0RE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1744_06 : ~halts (TM_from_str "1RB0LB_0LB1RC_1RD---_1LE0RG_1RF0LF_1RB0LE_1RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RB1LC_1LD---_1RE0LG_1LF0RF_1LB0RE_1LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1744_07 : ~halts (TM_from_str "1RB0LB_0LC0LD_0RE1LD_1LC1LF_0RF1RE_1RA0RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RD_0LE1RD_1RC1RF_0LF1LE_1LA0LG_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1744_08 : ~halts (TM_from_str "1RB0LB_0LC0RE_0RE1LD_0LB0LA_1RF---_1RB0RG_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LE_0LE1RD_0RB0RA_1LF---_1LB0LG_1RB1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1744_09 : ~halts (TM_from_str "1RB0LB_0LC0RG_0LE1LD_1LB0LF_1RF0RG_0RA---_0LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LG_0RE1RD_1RB0RF_1LF0LG_0LA---_0RD0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1744_10 : ~halts (TM_from_str "1RB0LB_0LC1LD_1LA1LC_---1LE_0RF0RA_1LB1RG_1RE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RD_1RA1RC_---1RE_0LF0LA_1RB1LG_1LE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1744_11 : ~halts (TM_from_str "1RB0LB_0RC1LA_1LD0LE_0LA0LC_1RE0RF_0RD1RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RA_1RD0RE_0RA0RC_1LE0LF_0LD1LG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1744_12 : ~halts (TM_from_str "1RB0LB_0RC1LC_1LD0RE_1LE---_0LA1LF_0LA1RG_0LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RC_1RD0LE_1RE---_0RA1RF_0RA1LG_0RC1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1744_13 : ~halts (TM_from_str "1RB0LB_0RC1LG_1LD1LE_1RE---_0RG1LF_0LA1RC_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RG_1RD1RE_1LE---_0LG1RF_0RA1LC_0RF0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1744_14 : ~halts (TM_from_str "1RB0LB_1LC0LB_---0LD_1RE0LA_1LE1RF_1LA0RG_1LB1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RB_---0RD_1LE0RA_1RE1LF_1RA0LG_1RB1LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1744_15 : ~halts (TM_from_str "1RB0LB_1LC0LC_1LA1RD_0RE0LB_0RF1RG_1LB---_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RC_1RA1LD_0LE0RB_0LF1LG_1RB---_0RG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1744_16 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LD0RA_0RE0LA_1RC1RF_1RD1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1RD0LA_0LE0RA_1LC1LF_1LD1LG_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1744_17 : ~halts (TM_from_str "1RB0LB_1LC0RE_1LF0LD_1LA1RC_0RA0RG_1RB0RA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LE_1RF0RD_1RA1LC_0LA0LG_1LB0LA_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1744_18 : ~halts (TM_from_str "1RB0LB_1LC0RF_1LF0LD_1LE1LA_0RA1RA_0LE1LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_1RF0RD_1RE1RA_0LA1LA_0RE1RG_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1744_19 : ~halts (TM_from_str "1RB0LB_1LC1RD_1LA1RC_0LA0RE_0RF0RA_0RG---_1RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LD_1RA1LC_0RA0LE_0LF0LA_0LG---_1LG1RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1744_20 : ~halts (TM_from_str "1RB0LB_1LC1RE_1LF0LD_1LA1LG_0RF0RB_1RA0LC_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1RF0RD_1RA1RG_0LF0LB_1LA0RC_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1744_21 : ~halts (TM_from_str "1RB0LB_1LC1RF_---0LD_1LE0LE_0RF0LE_0LG1RA_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_---0RD_1RE0RE_0LF0RE_0RG1LA_0RA0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1744_22 : ~halts (TM_from_str "1RB0LB_1LC1RF_---0LD_1RE0LA_0RF1RG_1LB1RE_1RE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_---0RD_1LE0RA_0LF1LG_1RB1LE_1LE1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1744_23 : ~halts (TM_from_str "1RB0LB_1LC1RF_---1LD_1LE0LA_1LF0RB_1RB0RG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_---1RD_1RE0RA_1RF0LB_1LB0LG_1LF0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1744_24 : ~halts (TM_from_str "1RB0LB_1LC1RF_1RD0LC_1LE0RB_1LC0LE_1RA0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_1LD0RC_1RE0LB_1RC0RE_1LA0LG_0RD---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
