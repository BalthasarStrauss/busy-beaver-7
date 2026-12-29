(* CTL7D_6263.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6263) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6263_00 : ~halts (TM_from_str "1RB0RF_0RC0RA_0LD---_1LE0RA_0RA0LF_1LG1LC_1RA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC0LA_0RD---_1RE0LA_0LA0RF_1RG1RC_1LA1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6263_01 : ~halts (TM_from_str "1RB0RF_0RC1LE_0LD0RA_1LB0LF_0RD1RC_1LA1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0LC1RE_0RD0LA_1RB0RF_0LD1LC_1RA1RG_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6263_02 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LD---_0LD1RA_0RB1RF_0LG0LB_1RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LE_1RD---_0RD1LA_0LB1LF_0RG0RB_1LC1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6263_03 : ~halts (TM_from_str "1RB0RG_0RC1LA_0RD0LE_1RE---_1LE0LF_0LF1RG_0RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RA_0LD0RE_1LE---_1RE0RF_0RF1LG_0LA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6263_04 : ~halts (TM_from_str "1RB0RG_0RC1RE_0RD0RB_0RE1LG_1LF0LC_0LF1RA_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LE_0LD0LB_0LE1RG_1RF0RC_0RF1LA_1RC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6263_05 : ~halts (TM_from_str "1RB0RG_1LC1RE_0LF0LD_0RA0LC_0RB0LA_0RE1LF_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_0RF0RD_0LA0RC_0LB0RA_0LE1RF_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6263_06 : ~halts (TM_from_str "1RB1LA_0RC1LE_1LD---_0LD1RA_1RG0RF_0RB0RE_1LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_0LC1RE_1RD---_0RD1LA_1LG0LF_0LB0LE_1RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6263_07 : ~halts (TM_from_str "1RB1LB_0RC0LA_1LD1RG_0LE0LB_---1LF_1RA0RD_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_0LC0RA_1RD1LG_0RE0RB_---1RF_1LA0LD_1RA1LC") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6263_08 : ~halts (TM_from_str "1RB1LB_1RC0RF_1LD1LA_1LE0RD_0LE1RA_1RG0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1LC0LF_1RD1RA_1RE0LD_0RE1LA_1LG0LB_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6263_09 : ~halts (TM_from_str "1RB1LC_1LC1RG_0LD1LB_0RE0RB_0RF---_0RA1RF_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LG_0RD1RB_0LE0LB_0LF---_0LA1LF_0LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6263_10 : ~halts (TM_from_str "1RB1LC_1RC---_1RD0LG_1LE1RB_0RD0LF_0RE0LE_1RC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC---_1LD0RG_1RE1LB_0LD0RF_0LE0RE_1LC0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6263_11 : ~halts (TM_from_str "1RB1LC_1RC0RD_1LA0LB_0LE1RE_1RF0RB_1RG---_1RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LD_1RA0RB_0RE1LE_1LF0LB_1LG---_1LC0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6263_12 : ~halts (TM_from_str "1RB1LD_0LC1RC_1LB1LA_0RF1RE_1LC0RE_---1RG_1RG1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LC_1RB1RA_0LF1LE_1RC0LE_---1LG_1LG1LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6263_13 : ~halts (TM_from_str "1RB1LD_0RC0LA_0RD1RG_1LE0LB_0LF1RC_1LB0LD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_0LD1LG_1RE0RB_0RF1LC_1RB0RD_1LE---") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6263_14 : ~halts (TM_from_str "1RB1LD_0RC1RF_1LD1RA_0LE0LG_---0LF_1RC0LD_0RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LF_1RD1LA_0RE0RG_---0RF_1LC0RD_0LF1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6263_15 : ~halts (TM_from_str "1RB1LD_1LC1RA_---1LA_0LE0RB_0LG0LF_0RA---_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LA_---1RA_0RE0LB_0RG0RF_0LA---_1RD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6263_16 : ~halts (TM_from_str "1RB1LE_0LC1LB_---1LD_0RA1RG_1LF1LB_1RG0LF_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC1RB_---1RD_0LA1LG_1RF1RB_1LG0RF_1RA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6263_17 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RF_0LA1LE_1LB0LC_1LD1RF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LF_0RA1RE_1RB0RC_1RD1LF_0LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6263_18 : ~halts (TM_from_str "1RB1LE_0RC0LG_1LD0RF_0RA0LE_0LA1LA_1LG1RC_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC0RG_1RD0LF_0LA0RE_0RA1RA_1RG1LC_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6263_19 : ~halts (TM_from_str "1RB1LE_0RC1LD_1LD0RF_0LA---_1LB0LC_1LD1RG_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0LC1RD_1RD0LF_0RA---_1RB0RC_1RD1LG_1RA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6263_20 : ~halts (TM_from_str "1RB1LE_1LC1RG_0LE0LD_0LB0LB_0RE0RF_1RG---_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1LG_0RE0RD_0RB0RB_0LE0LF_1LG---_1RD0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6263_21 : ~halts (TM_from_str "1RB1LE_1RC0LE_1LD---_0LD1RA_1LE0RF_0RG1LD_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1LC0RE_1RD---_0RD1LA_1RE0LF_0LG1RD_0LB0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6263_22 : ~halts (TM_from_str "1RB1LF_0LC1RA_1RG1LD_0LE0LD_0RF1LC_0RB0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0RC1LA_1LG1RD_0RE0RD_0LF1RC_0LB0LA_1LF---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6263_23 : ~halts (TM_from_str "1RB1LF_0RC1LE_1LD---_0LD1RA_1RG0RF_0RB0RE_1LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RE_1RD---_0RD1LA_1LG0LF_0LB0LE_1RD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6263_24 : ~halts (TM_from_str "1RB1LF_0RC1LG_0RD1RD_1LE---_0LE1RA_0RB0RF_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_0LC1RG_0LD1LD_1RE---_0RE1LA_0LB0LF_1RG1RA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
