(* CTL7D_6434.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6434) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6434_00 : ~halts (TM_from_str "1RB0LC_1LA1RE_0LD---_0RD0RE_1LF0LG_1LB0LD_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0RD---_0LD0LE_1RF0RG_1RB0RD_1LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6434_01 : ~halts (TM_from_str "1RB0LC_1LC0RA_0RF0LD_1LE1LG_1RF1LB_1LC0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LA_0LF0RD_1RE1RG_1LF1RB_1RC0LD_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6434_02 : ~halts (TM_from_str "1RB0LD_1LC0LG_1LC1LD_1RE0RB_0RF0RE_1RA---_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RG_1RC1RD_1LE0LB_0LF0LE_1LA---_0RG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6434_03 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD1RE_1LD0LE_1LC1RF_0RG---_0RB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_0LD1LE_1RD0RE_1RC1LF_0LG---_0LB0LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6434_04 : ~halts (TM_from_str "1RB0LD_1RC0RB_1LA0RB_1LE1LE_1RC0LF_0LA1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LB_1RA0LB_1RE1RE_1LC0RF_0RA1RG_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6434_05 : ~halts (TM_from_str "1RB0LE_0LB0LC_0RD1LG_1LE1LC_0RF0LA_1RD1RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RB0RC_0LD1RG_1RE1RC_0LF0RA_1LD1LF_---0LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6434_06 : ~halts (TM_from_str "1RB0LE_0LC1LG_1LA0RD_1RC0RE_1LF1LB_1RD1LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1RG_1RA0LD_1LC0LE_1RF1RB_1LD1RC_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6434_07 : ~halts (TM_from_str "1RB0LE_0LC1RD_1LG0RD_1RE---_1LF0RA_0RD0LB_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0RC1LD_1RG0LD_1LE---_1RF0LA_0LD0RB_0RF0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6434_08 : ~halts (TM_from_str "1RB0LE_0RC0LD_1RD0RG_1LD1LA_0LF0RF_1RA---_0RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0RD_1LD0LG_1RD1RA_0RF0LF_1LA---_0LB1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6434_09 : ~halts (TM_from_str "1RB0LE_0RC0RF_1RD0LF_1LA---_0LE1RA_1LF0RG_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC0LF_1LD0RF_1RA---_0RE1LA_1RF0LG_1LF0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6434_10 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD1LF_1LE---_0LF0RB_0RB1LG_0LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_0RD1RF_1RE---_0RF0LB_0LB1RG_0RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6434_11 : ~halts (TM_from_str "1RB0LE_1LC---_1LC0LD_1RE0RG_1RF1LB_1RA0RF_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RC0RD_1LE0LG_1LF1RB_1LA0LF_0RG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6434_12 : ~halts (TM_from_str "1RB0LE_1LC0RC_0LA1RD_1RF0RB_1LA0LF_0RG0LE_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LC_0RA1LD_1LF0LB_1RA0RF_0LG0RE_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6434_13 : ~halts (TM_from_str "1RB0LE_1RC0LG_1LD1LG_---1LE_1RF1LF_0RB0LC_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RG_1RD1RG_---1RE_1LF1RF_0LB0RC_0LA1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6434_14 : ~halts (TM_from_str "1RB0LF_0RC1LF_1RD1RC_1LE1RG_0RD0LA_1RD0LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RF_1LD1LC_1RE1LG_0LD0RA_1LD0RE_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6434_15 : ~halts (TM_from_str "1RB0LF_1LC0LD_0RD1RC_1LE0RC_1LF---_0LB1LG_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0RD_0LD1LC_1RE0LC_1RF---_0RB1RG_0RE0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6434_16 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD1LA_0LC1RE_0RA1RB_0RA1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1RD1RA_0RC1LE_0LA1LB_0LA1RG_0LD---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6434_17 : ~halts (TM_from_str "1RB0LG_1LB0RC_1RD1RC_1LE1LA_0RC0LF_0LA0LE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RB0LC_1LD1LC_1RE1RA_0LC0RF_0RA0RE_---0LD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6434_18 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RE0LD_0LC0LF_0RA0RE_1LC0LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LE_0LE0RD_0RC0RF_0LA0LE_1RC0RA_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6434_19 : ~halts (TM_from_str "1RB0RA_1LC0RC_1LF0LD_0RE0LA_1LD1RE_0LG---_1RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LC_1RF0RD_0LE0RA_1RD1LE_0RG---_1LE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6434_20 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LD0LC_0LE1LE_1RF0LA_1RE1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1RD0RC_0RE1RE_1LF0RA_1LE1RG_---1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6434_21 : ~halts (TM_from_str "1RB0RB_0LC1RA_0RA1RD_1RE1LE_1LC0LF_---1LG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0RC1LA_0LA1LD_1LE1RE_1RC0RF_---1RG_1RC0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6434_22 : ~halts (TM_from_str "1RB0RC_0RC0RE_1LD1RE_0LC1LE_1LF1RG_---1LA_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_0LC0LE_1RD1LE_0RC1RE_1RF1LG_---1RA_1RC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6434_23 : ~halts (TM_from_str "1RB0RC_1LC0RF_0LD1LB_1LE1RE_0LF1LD_0RG0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1RC0LF_0RD1RB_1RE1LE_0RF1RD_0LG0LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6434_24 : ~halts (TM_from_str "1RB0RC_1RC0LF_0RD0RC_1RE0RB_0RF---_1LF1LG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC0RF_0LD0LC_1LE0LB_0LF---_1RF1RG_1LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
