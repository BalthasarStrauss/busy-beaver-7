(* CTL7D_1152.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1152) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1152_00 : ~halts (TM_from_str "1RB0LF_1LC1RD_---1LA_0RE0LB_1LB1RE_0LG0LC_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LD_---1RA_0LE0RB_1RB1LE_0RG0RC_1LD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1152_01 : ~halts (TM_from_str "1RB0LF_1LC1RE_0LE0LD_1LE0LG_1LA0RE_1LB1LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_0RE0RD_1RE0RG_1RA0LE_1RB1RD_---0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1152_02 : ~halts (TM_from_str "1RB0LF_1LC1RF_0LE1LD_1LB0RG_0RA0LC_0LD0RB_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LF_0RE1RD_1RB0LG_0LA0RC_0RD0LB_1LE---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1152_03 : ~halts (TM_from_str "1RB0LF_1LC1RF_1LA1LD_0RE0LC_---1LB_1RB0RG_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LF_1RA1RD_0LE0RC_---1RB_1LB0LG_0LD1LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1152_04 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RG_1LE0RF_---1LF_1RC0LA_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LG_1RE0LF_---1RF_1LC0RA_0RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1152_05 : ~halts (TM_from_str "1RB0LF_1RC---_1RD0RG_1LE0RF_1RD1LF_1RE0LA_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD0LG_1RE0LF_1LD1RF_1LE0RA_0RF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1152_06 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD0RD_0RE1RG_1LF1LF_1LA0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD0LD_0LE1LG_1RF1RF_1RA0RE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1152_07 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RA_1LG1LE_1LA1LA_0LE1LD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LA_1RG1RE_1RA1RA_0RE1RD_---1RF") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1152_08 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD1RG_1RE---_1LF0LA_1LA1LE_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD1LG_1LE---_1RF0RA_1RA1RE_1LA0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1152_09 : ~halts (TM_from_str "1RB0LF_1RC0RB_1RD0RA_0RE1RG_1RF1RF_1LA0LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LB_1LD0LA_0LE1LG_1LF1LF_1RA0RF_0LF---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1152_10 : ~halts (TM_from_str "1RB0LF_1RC0RE_0LD0LD_1LA1LD_1RA1LA_0LG0LE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_0RD0RD_1RA1RD_1LA1RA_0RG0RE_1LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1152_11 : ~halts (TM_from_str "1RB0LF_1RC0RE_1LD0LF_0RC1LB_1RF0LC_1RG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LE_1RD0RF_0LC1RB_1LF0RC_1LG0RD_1LA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1152_12 : ~halts (TM_from_str "1RB0LF_1RC0RF_0RD0RG_1LE---_1LF0RB_1RE0LA_1LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_0LD0LG_1RE---_1RF0LB_1LE0RA_1RD1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1152_13 : ~halts (TM_from_str "1RB0LF_1RC0RF_1LD0LD_1RE1LC_1RA---_1RG1LF_1RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LF_1RD0RD_1LE1RC_1LA---_1LG1RF_1LD1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1152_14 : ~halts (TM_from_str "1RB0LF_1RC1LB_0RD1RE_1LB0LB_1LA0RG_---1LA_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RB_0LD1LE_1RB0RB_1RA0LG_---1RA_1RD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1152_15 : ~halts (TM_from_str "1RB0LF_1RC1LD_1LB0RE_1RA1LB_1RB0RB_0LG1LA_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RD_1RB0LE_1LA1RB_1LB0LB_0RG1RA_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1152_16 : ~halts (TM_from_str "1RB0LF_1RC1RB_1RD1RA_1RE0RA_1LF1RG_0LA0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LB_1LD1LA_1LE0LA_1RF1LG_0RA0RE_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1152_17 : ~halts (TM_from_str "1RB0LF_1RC1RF_1LD0LA_0RE0LE_---1LA_1LC0RG_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1RD0RA_0LE0RE_---1RA_1RC0LG_0LC1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1152_18 : ~halts (TM_from_str "1RB0LF_1RC1RG_1RD0RB_1RE0RG_0LF---_0LB1LF_1RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LG_1LD0LB_1LE0LG_0RF---_0RB1RF_1LA1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1152_19 : ~halts (TM_from_str "1RB0LG_0LC0RA_1LF1LD_0LE1LE_1LA1LC_---0LG_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LA_1RF1RD_0RE1RE_1RA1RC_---0RG_1LA1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1152_20 : ~halts (TM_from_str "1RB0LG_0LC0RB_0RA1LD_0LE0LD_1LA1LF_0RG---_1LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LB_0LA1RD_0RE0RD_1RA1RF_0LG---_1RD0LG") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1152_21 : ~halts (TM_from_str "1RB0LG_0LC0RD_1LA1LC_0LF0RE_1LD0RF_1RB1RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LD_1RA1RC_0RF0LE_1RD0LF_1LB1LB_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1152_22 : ~halts (TM_from_str "1RB0LG_0LC0RE_0LD1LC_1RA1LF_1RA1LA_0LE1LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LE_0RD1RC_1LA1RF_1LA1RA_0RE1RD_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1152_23 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LA1LD_1LC---_1LG1RF_0RG0RB_1LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LE_1RA1RD_1RC---_1RG1LF_0LG0LB_1RB1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1152_24 : ~halts (TM_from_str "1RB0LG_0LC0RF_---1LD_1LE1RF_1RD0LB_1RB1LG_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LF_---1RD_1RE1LF_1LD0RB_1LB1RG_0LD0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
