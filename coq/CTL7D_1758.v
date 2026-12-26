(* CTL7D_1758.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1758) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1758_00 : ~halts (TM_from_str "1RB0RD_1LC1RE_1LD0LD_1RA0LC_0RF0RD_1LD0RG_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LE_1RD0RD_1LA0RC_0LF0LD_1RD0LG_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1758_01 : ~halts (TM_from_str "1RB0RD_1LC1RF_0LD0LB_0RE0LB_0RF1RG_0RB1RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_0RD0RB_0LE0RB_0LF1LG_0LB1LA_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1758_02 : ~halts (TM_from_str "1RB0RD_1LC1RF_1RB1LD_1LE0RC_1RB0LC_---1RG_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LF_1LB1RD_1RE0LC_1LB0RC_---1LG_1RC1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1758_03 : ~halts (TM_from_str "1RB0RD_1LC1RG_1LD0LC_1LE1RB_1LF---_1LG1LG_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1LG_1RD0RC_1RE1LB_1RF---_1RG1RG_1LA0LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1758_04 : ~halts (TM_from_str "1RB0RD_1RC0LC_0LD0RC_0RA1LE_0LA0LF_0LB0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0RC_0RD0LC_0LA1RE_0RA0RF_0RB0RG_0RB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1758_05 : ~halts (TM_from_str "1RB0RD_1RC0RD_1LD0LG_1RA0LE_0LC0LF_1LE0RF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LD_1RD0RG_1LA0RE_0RC0RF_1RE0LF_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1758_06 : ~halts (TM_from_str "1RB0RD_1RC0RF_1LD0LE_1RA0LC_1LC0RA_0RG---_1LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LF_1RD0RE_1LA0RC_1RC0LA_0LG---_1RD1LC") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1758_07 : ~halts (TM_from_str "1RB0RD_1RC0RG_1LD0RF_1RE0LD_0LF---_0LG1LF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC0LG_1RD0LF_1LE0RD_0RF---_0RG1RF_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1758_08 : ~halts (TM_from_str "1RB0RD_1RC1LF_1LD1RA_1LE1RD_0LG1LB_---0LE_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1RF_1RD1LA_1RE1LD_0RG1RB_---0RE_1LD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1758_09 : ~halts (TM_from_str "1RB0RD_1RC1RB_1LD1RF_1RA0LE_1LD0LD_1RG---_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LB_1RD1LF_1LA0RE_1RD0RD_1LG---_1RD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1758_10 : ~halts (TM_from_str "1RB0RD_1RC1RF_0LA0RE_0LE1LD_0RF0LE_1RG---_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LF_0RA0LE_0RE1RD_0LF0RE_1LG---_0RD1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1758_11 : ~halts (TM_from_str "1RB0RD_1RC1RG_1LD0RF_0RF0LE_1LB1LE_0RA0LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1LC1LG_1RD0LF_0LF0RE_1RB1RE_0LA0RA_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1758_12 : ~halts (TM_from_str "1RB0RE_0LC---_0LG1LD_0LE0LF_1LF1RE_1RA1LC_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC---_0RG1RD_0RE0RF_1RF1LE_1LA1RC_0LD0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1758_13 : ~halts (TM_from_str "1RB0RE_0LC---_0LG1LD_1RA0LC_1RF0RD_1LC0RC_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC---_0RG1RD_1LA0RC_1LF0LD_1RC0LC_1LF1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1758_14 : ~halts (TM_from_str "1RB0RE_0LC0LF_1RD1LB_1RE1LF_1RG0RA_1LE1LC_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0RF_1LD1RB_1LE1RF_1LG0LA_1RE1RC_---1LF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1758_15 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RC_1RA0LB_0RA0LG_0RD1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LC_1LA0RB_0LA0RG_0LD1LG_0LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1758_16 : ~halts (TM_from_str "1RB0RE_0LC0RF_1LD1RC_1RA0LB_0RA1RG_0RD0LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0RC0LF_1RD1LC_1LA0RB_0LA1LG_0LD0RB_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1758_17 : ~halts (TM_from_str "1RB0RE_0RC---_1LD1RD_1LE0LC_0RF0LD_0RC1RG_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_1RD1LD_1RE0RC_0LF0RD_0LC1LG_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1758_18 : ~halts (TM_from_str "1RB0RE_0RC0LB_1RD1RA_1LB1LD_---1RF_1RG1RE_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RB_1LD1LA_1RB1RD_---1LF_1LG1LE_0RC0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1758_19 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LB1RD_0LA1RA_1LF---_1LG1LG_0RB0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RD_1RB1LD_0RA1LA_1RF---_1RG1RG_0LB0RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1758_20 : ~halts (TM_from_str "1RB0RE_0RC0LG_1LD1RE_1LE1LF_1RA0LD_0LB---_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RG_1RD1LE_1RE1RF_1LA0RD_0RB---_1RA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1758_21 : ~halts (TM_from_str "1RB0RE_1LC0LA_1RD0LB_0LA1RE_0RD0RF_0LD1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RA_1LD0RB_0RA1LE_0LD0LF_0RD1LG_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1758_22 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RA1LD_1RD0LB_1RF0RB_1RA0RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1LA1RD_1LD0RB_1LF0LB_1LA0LG_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1758_23 : ~halts (TM_from_str "1RB0RE_1LC0LB_1RD0LB_1RA0RD_1RD0RF_0RE1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_1LD0RB_1LA0LD_1LD0LF_0LE1LG_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1758_24 : ~halts (TM_from_str "1RB0RE_1LC0LF_0RC1LD_1RA1LB_1LA1RA_0LG1RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RF_0LC1RD_1LA1RB_1RA1LA_0RG1LA_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
