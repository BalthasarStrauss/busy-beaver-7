(* CTL7D_5475.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5475) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5475_00 : ~halts (TM_from_str "1RB1LF_1LC1RE_0LA0LD_1RD1LE_1LG1RA_---0RE_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LE_0RA0RD_1LD1RE_1RG1LA_---0LE_0RD0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5475_01 : ~halts (TM_from_str "1RB1LF_1RC---_1RD0LA_1RE0LF_0RF0RD_0LG0RC_1LG1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1LD0RA_1LE0RF_0LF0LD_0RG0LC_1RG1RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5475_02 : ~halts (TM_from_str "1RB1LF_1RC0LE_1RD1RE_1LD1LE_1LA0RC_0LB1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_1LD1LE_1RD1RE_1RA0LC_0RB1RG_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5475_03 : ~halts (TM_from_str "1RB1LF_1RC0RC_0LD0RA_0LB1LE_1LA0LD_0RC0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LC_0RD0LA_0RB1RE_1RA0RD_0LC0RG_1RE---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5475_04 : ~halts (TM_from_str "1RB1LF_1RC0RC_0LD0RA_0LB1LE_1LA0LD_0RC0LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LC_0RD0LA_0RB1RE_1RA0RD_0LC0RG_1LC---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5475_05 : ~halts (TM_from_str "1RB1LF_1RC1RA_1RD1LC_1RE0LG_1LA0RD_---0LC_0RE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LA_1LD1RC_1LE0RG_1RA0LD_---0RC_0LE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5475_06 : ~halts (TM_from_str "1RB1LG_0LC---_1RA0RD_0RE1RD_1LF1RD_0LA0LF_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC---_1LA0LD_0LE1LD_1RF1LD_0RA0RF_0RF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5475_07 : ~halts (TM_from_str "1RB1LG_0RC0LD_1LD0RF_0LE---_1RA1LF_0LA1LB_0RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RD_1RD0LF_0RE---_1LA1RF_0RA1RB_0LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5475_08 : ~halts (TM_from_str "1RB1LG_0RC1RD_1LA0RD_1LE0LC_1LD0RF_0RD1RF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LD_1RA0LD_1RE0RC_1RD0LF_0LD1LF_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5475_09 : ~halts (TM_from_str "1RB1LG_0RC1RF_0LD1RA_1LE1LD_---1RB_1LA1RC_0LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LF_0RD1LA_1RE1RD_---1LB_1RA1LC_0RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5475_10 : ~halts (TM_from_str "1RB1LG_1LC---_0RD0LC_0RE0LA_1RF1RD_1LD1LA_1RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_0LD0RC_0LE0RA_1LF1LD_1RD1RA_1LE1RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5475_11 : ~halts (TM_from_str "1RB1LG_1LC---_1LD0RD_1RE0RC_1LF1RD_1LB0LA_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC---_1RD0LD_1LE0LC_1RF1LD_1RB0RA_1RD0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5475_12 : ~halts (TM_from_str "1RB1LG_1LC0RB_1LD1LA_0LC0LE_1RF0RA_0RF1RB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LB_1RD1RA_0RC0RE_1LF0LA_0LF1LB_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5475_13 : ~halts (TM_from_str "1RB1LG_1LC0RF_0RF0LD_0RD1LE_1RB0LA_1RE0LC_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LF_0LF0RD_0LD1RE_1LB0RA_1LE0RC_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5475_14 : ~halts (TM_from_str "1RB1LG_1LC1RF_1LD0LC_1RD1LE_---1LF_1LA0RA_0RF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LF_1RD0RC_1LD1RE_---1RF_1RA0LA_0LF1LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5475_15 : ~halts (TM_from_str "1RB1RA_0LB0RC_1LD0LE_1LE1LG_0RA1LF_0RD0LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0RB0LC_1RD0RE_1RE1RG_0LA1RF_0LD0RC_1LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5475_16 : ~halts (TM_from_str "1RB1RA_0RC0RA_1LD0LG_1LE0LA_0LD0LF_1LG1LB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_0LC0LA_1RD0RG_1RE0RA_0RD0RF_1RG1RB_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5475_17 : ~halts (TM_from_str "1RB1RA_1LC---_1RE1LD_0LC1LF_0RA0RE_1LE0LG_1RB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC---_1LE1RD_0RC1RF_0LA0LE_1RE0RG_1LB0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5475_18 : ~halts (TM_from_str "1RB1RA_1LC0LA_0LE0LD_0LC0RF_1RF1LD_1RG---_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RA_0RE0RD_0RC0LF_1LF1RD_1LG---_1LA0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5475_19 : ~halts (TM_from_str "1RB1RA_1LC0LB_1LD1LB_1RE0RD_1LA1RF_---0RG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RB_1RD1RB_1LE0LD_1RA1LF_---0LG_1LD0RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5475_20 : ~halts (TM_from_str "1RB1RA_1LC0LF_0LE0LD_0RB0LC_0RA1LF_---0RG_1LE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0RF_0RE0RD_0LB0RC_0LA1RF_---0LG_1RE1LB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5475_21 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LF0LD_1LE1LG_0LC0LE_0RG---_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1RF0RD_1RE1RG_0RC0RE_0LG---_1RB0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5475_22 : ~halts (TM_from_str "1RB1RA_1LC0RA_1LG1LD_1LA1LE_0LB0LF_0RG0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LA_1RG1RD_1RA1RE_0RB0RF_0LG0RD_1RA---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5475_23 : ~halts (TM_from_str "1RB1RA_1LC0RB_1LD0LB_0RA0LE_0RC0LF_0LG1LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_1RD0RB_0LA0RE_0LC0RF_0RG1RD_0RE---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5475_24 : ~halts (TM_from_str "1RB1RA_1LC0RB_1LF1RD_1RA0LE_---1LD_1LG1LG_0LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC0LB_1RF1LD_1LA0RE_---1RD_1RG1RG_0RC0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
