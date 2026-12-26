(* CTL7D_1362.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1362) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1362_00 : ~halts (TM_from_str "1RB1RA_1LC1RB_1LF1LD_1LA1LE_---0LC_0LG0LF_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LB_1RF1RD_1RA1RE_---0RC_0RG0RF_1LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1362_01 : ~halts (TM_from_str "1RB1RA_1LC1RB_1RD0LD_1LE0RB_1RA0LF_1LG0LB_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LB_1LD0RD_1RE0LB_1LA0RF_1RG0RB_---1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1362_02 : ~halts (TM_from_str "1RB1RA_1LC1RB_1RD0LD_1LE0RB_1RA0LF_1LG0LB_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LB_1LD0RD_1RE0LB_1LA0RF_1RG0RB_---1LD") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1362_03 : ~halts (TM_from_str "1RB1RA_1LC1RB_1RF0LD_1LE0RB_1RA0LG_---0RB_0LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LB_1LF0RD_1RE0LB_1LA0RG_---0LB_0RF0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1362_04 : ~halts (TM_from_str "1RB1RA_1LC1RB_1RG0LD_1LE1RF_1RA0LF_0LG0LB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LB_1LG0RD_1RE1LF_1LA0RF_0RG0RB_---0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1362_05 : ~halts (TM_from_str "1RB1RA_1LC1RC_0LE1LD_1LC0RG_1LF0RE_1LG---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LC_0RE1RD_1RC0LG_1RF0LE_1RG---_1LA0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1362_06 : ~halts (TM_from_str "1RB1RA_1LC1RC_1LD0RC_0LE0LF_1RA1LE_0RC1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LC_1RD0LC_0RE0RF_1LA1RE_0LC1RG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1362_07 : ~halts (TM_from_str "1RB1RA_1LC1RC_1LE1LD_1LC0RE_1LF0LD_1LG---_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LC_1RE1RD_1RC0LE_1RF0RD_1RG---_1LA0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1362_08 : ~halts (TM_from_str "1RB1RA_1LC1RC_1LE1LD_1LC0RF_0RE1LF_1LG0LD_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LC_1RE1RD_1RC0LF_0LE1RF_1RG0RD_0LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1362_09 : ~halts (TM_from_str "1RB1RA_1LC1RC_1LE1LD_1LC0RG_0LF1LG_0RG---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LC_1RE1RD_1RC0LG_0RF1RG_0LG---_1LA0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1362_10 : ~halts (TM_from_str "1RB1RA_1LC1RC_1LE1LD_1LC0RG_0LF1LG_1RC---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LC_1RE1RD_1RC0LG_0RF1RG_1LC---_1LA0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1362_11 : ~halts (TM_from_str "1RB1RA_1LC1RC_1LE1LD_1LC0RG_1LF1LG_1LG---_1RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LC_1RE1RD_1RC0LG_1RF1RG_1RG---_1LA0RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1362_12 : ~halts (TM_from_str "1RB1RA_1LC1RC_1RD0RB_0LE1LC_---1LF_1LG1LF_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LC_1LD0LB_0RE1RC_---1RF_1RG1RF_0LA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1362_13 : ~halts (TM_from_str "1RB1RA_1LC1RC_1RF0LD_1LE0LG_0RB---_1LA0RF_1RE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LC_1LF0RD_1RE0RG_0LB---_1RA0LF_1LE1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1362_14 : ~halts (TM_from_str "1RB1RA_1LC1RD_0LD0LC_0LE1LF_1RF1RG_1RE0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LD_0RD0RC_0RE1RF_1LF1LG_1LE0LB_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1362_15 : ~halts (TM_from_str "1RB1RA_1LC1RD_0LE1LD_1LC0RB_1RF0LG_0RA---_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LD_0RE1RD_1RC0LB_1LF0RG_0LA---_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1362_16 : ~halts (TM_from_str "1RB1RA_1LC1RD_1LA0LC_1RE1LG_1RF1RA_1LD1LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LD_1RA0RC_1LE1RG_1LF1LA_1RD1RF_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1362_17 : ~halts (TM_from_str "1RB1RA_1LC1RD_1LE0RD_1RF0RB_0LF0LG_1LA0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LD_1RE0LD_1LF0LB_0RF0RG_1RA0RA_0RE---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1362_18 : ~halts (TM_from_str "1RB1RA_1LC1RD_1LF1LD_1LE0LC_1RA0RA_1LD0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LD_1RF1RD_1RE0RC_1LA0LA_1RD0RG_---0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1362_19 : ~halts (TM_from_str "1RB1RA_1LC1RE_---0LD_1LA0LF_1LE0RA_0LA1LG_0LC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_---0RD_1RA0RF_1RE0LA_0RA1RG_0RC0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1362_20 : ~halts (TM_from_str "1RB1RA_1LC1RE_---0LD_1LE1LF_0RA0LC_0LG0RA_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_---0RD_1RE1RF_0LA0RC_0RG0LA_1RE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1362_21 : ~halts (TM_from_str "1RB1RA_1LC1RE_---1LD_0RB1LF_0RF1RA_1LD0LG_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_---1RD_0LB1RF_0LF1LA_1RD0RG_0RF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1362_22 : ~halts (TM_from_str "1RB1RA_1LC1RE_0LD0LC_1LA0LG_1RE0RF_1RD0LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_0RD0RC_1RA0RG_1LE0LF_1LD0RA_---1RD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1362_23 : ~halts (TM_from_str "1RB1RA_1LC1RE_0LD1LC_0RA0LD_0RG0RF_1LA0LF_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_0RD1RC_0LA0RD_0LG0LF_1RA0RF_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1362_24 : ~halts (TM_from_str "1RB1RA_1LC1RE_0LD1LD_0RE0LC_1RF0LF_0RG0RA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LE_0RD1RD_0LE0RC_1LF0RF_0LG0LA_1RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
