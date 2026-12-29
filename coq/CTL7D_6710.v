(* CTL7D_6710.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6710) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6710_00 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD1RD_1LB0RA_1LF0LC_0RA0LB_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1RD1LD_1RB0LA_1RF0RC_0LA0RB_0RF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6710_01 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD1RD_1LB0RA_1LF0LC_0RA1LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1RD1LD_1RB0LA_1RF0RC_0LA1RD_1LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6710_02 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD1RD_1LB0RA_1LF0LC_0RD1LD_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1RD1LD_1RB0LA_1RF0RC_0LD1RD_0RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6710_03 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0RE_1RE0LB_0LF1LE_0LA1LE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_1LD0LE_1LE0RB_0RF1RE_0RA1RE_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6710_04 : ~halts (TM_from_str "1RB0RG_0RC0RE_1LC1LD_1LE0LE_0RF1RC_0LD1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LE_1RC1RD_1RE0RE_0LF1LC_0RD1LA_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6710_05 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RD0RB_1LE1RF_0LB0LD_0RA0RC_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RD_1LD0LB_1RE1LF_0RB0RD_0LA0LC_1LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6710_06 : ~halts (TM_from_str "1RB0RG_1LC0LG_0LD0LC_1LE0RB_1LF0LA_1RA---_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RG_0RD0RC_1RE0LB_1RF0RA_1LA---_1LA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6710_07 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD1RD_0LE0RC_1RA0LD_1RA---_0LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1RD1LD_0RE0LC_1LA0RD_1LA---_0RE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6710_08 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD1RD_0LE0RC_1RA0LD_1RA---_0LF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1RD1LD_0RE0LC_1LA0RD_1LA---_0RF1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6710_09 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LE1LD_0LE1RB_0RB0LD_1RC1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1RE1RD_0RE1LB_0LB0RD_1LC1LA_---0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6710_10 : ~halts (TM_from_str "1RB0RG_1LC1LD_1RB1LC_1RF0LE_0LD0RD_1RA1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RD_1LB1RC_1LF0RE_0RD0LD_1LA1LE_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6710_11 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE0LD_1LC1RB_1LF1RE_0RA0RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LE0RD_1RC1LB_1RF1LE_0LA0LB_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6710_12 : ~halts (TM_from_str "1RB1LA_1LC1LG_0RD1LD_1LE---_0RF0LG_0RG1RE_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC1RG_0LD1RD_1RE---_0LF0RG_0LG1LE_0RA0RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6710_13 : ~halts (TM_from_str "1RB1LA_1RC0LD_0RD0RF_1LE0LE_1LF0LG_1RC0LA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0RD_0LD0LF_1RE0RE_1RF0RG_1LC0RA_---1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6710_14 : ~halts (TM_from_str "1RB1LA_1RC0RE_1LD1RE_0RF0LC_0LD0RD_1RA1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC0LE_1RD1LE_0LF0RC_0RD0LD_1LA1LG_0LA---") (RWL_mod_FAR 40000 20000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6710_15 : ~halts (TM_from_str "1RB1LA_1RC1LG_1RD0RA_1RE---_1LE0LF_1LB0LF_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RG_1LD0LA_1LE---_1RE0RF_1RB0RF_1RA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6710_16 : ~halts (TM_from_str "1RB1LA_1RC1RG_1RD0LF_0RE0LG_1LF0LC_0LA---_0RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1LG_1LD0RF_0LE0RG_1RF0RC_0RA---_0LA0LC") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6710_17 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LD0LG_0RB1RE_0RF0LA_1LG0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RD0RG_0LB1LE_0LF0RA_1RG0LG_1RD---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6710_18 : ~halts (TM_from_str "1RB1LC_0LB0RC_1RD0LF_1RE1LD_0LC0RG_1LA1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RB0LC_1LD0RF_1LE1RD_0RC0LG_1RA1RF_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6710_19 : ~halts (TM_from_str "1RB1LC_0RC---_0RD1RG_0RE1RC_1LE0LF_0LG0LE_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC---_0LD1LG_0LE1LC_1RE0RF_0RG0RE_1LA0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6710_20 : ~halts (TM_from_str "1RB1LC_0RC1RD_1LA0LE_1RE0RB_0RF1RG_1RC---_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LD_1RA0RE_1LE0LB_0LF1LG_1LC---_0RA0LG") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6710_21 : ~halts (TM_from_str "1RB1LC_1LC0LC_1RD1LB_0LF0RE_1LF0RA_1RG0LD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RC_1LD1RB_0RF0LE_1RF0LA_1LG0RD_---1LA") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6710_22 : ~halts (TM_from_str "1RB1LC_1LC0LG_1RD1LB_---1RE_1RA0LF_0RA0RF_0LD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RG_1LD1RB_---1LE_1LA0RF_0LA0LF_0RD1RB") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6710_23 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LA1LA_0LF1RE_1LA0RD_1RG---_0RG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_0RA1RA_0RF1LE_1RA0LD_1LG---_0LG0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6710_24 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LA1LA_0LF1RE_1LA0RD_1RG---_0RG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_0RA1RA_0RF1LE_1RA0LD_1LG---_0LG1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
