(* CTL7D_6828.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6828) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6828_00 : ~halts (TM_from_str "1RB---_1RC0RC_1LD0LG_0RB1LE_1RF0LE_1LG0LD_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LC_1RD0RG_0LB1RE_1LF0RE_1RG0RD_0LB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6828_01 : ~halts (TM_from_str "1RB---_1RC0RD_1LD0LE_1RE0LC_1LD1LF_0RF0RG_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LD_1RD0RE_1LE0RC_1RD1RF_0LF0LG_1LC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6828_02 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1LC_1RB0LC_1RF0RE_0RG0RD_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD1RC_1LB0RC_1LF0LE_0LG0LD_1LA1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6828_03 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1LG_1LA1LD_0LA0LF_1LF0LD_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD1RG_1RA1RD_0RA0RF_1RF0RD_0LE0LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6828_04 : ~halts (TM_from_str "1RB---_1RC0RF_0LD0LC_1RA0RE_1LC1RG_1LD1RF_1LE1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_0RD0RC_1LA0LE_1RC1LG_1RD1LF_1RE1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6828_05 : ~halts (TM_from_str "1RB---_1RC0RF_1LD0LG_0RC1LE_1RF0LE_1LG0LD_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LF_1RD0RG_0LC1RE_1LF0RE_1RG0RD_0LB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6828_06 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0LF_1RE0LE_0LD1LF_0LC1LA_0RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0RF_1LE0RE_0RD1RF_0RC1RA_0LG0LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6828_07 : ~halts (TM_from_str "1RB---_1RC1LB_1RD0RG_1LE0LE_0LF0LD_0RG1RA_1RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RB_1LD0LG_1RE0RE_0RF0RD_0LG1LA_1LB1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6828_08 : ~halts (TM_from_str "1RB---_1RC1LE_0RD0LF_1RE0RA_0LB0RC_1LB0LG_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_0LD0RF_1LE0LA_0RB0LC_1RB0RG_1RC1LE") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6828_09 : ~halts (TM_from_str "1RB---_1RC1LE_1LD0RF_1LB0LE_0LD1RF_0RE1RG_1RD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RE_1RD0LF_1RB0RE_0RD1LF_0LE1LG_1LD0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6828_10 : ~halts (TM_from_str "1RB---_1RC1LF_0RD1RE_1LE0RE_1LC0LB_1RE0LG_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RF_0LD1LE_1RE0LE_1RC0RB_1LE0RG_0RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6828_11 : ~halts (TM_from_str "1RB---_1RC1LG_1RD0RB_1RE0RA_1RF1RB_1LC0LF_0LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1LD0LB_1LE0LA_1LF1LB_1RC0RF_0RF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6828_12 : ~halts (TM_from_str "1RB---_1RC1RA_1RD1RG_1LE0LF_1RB0LD_1LE0RB_1RE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1LD1LG_1RE0RF_1LB0RD_1RE0LB_1LE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6828_13 : ~halts (TM_from_str "1RB---_1RC1RC_1LD0RG_0RC0LE_0LE1LF_1LA0LF_0LD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LC_1RD0LG_0LC0RE_0RE1RF_1RA0RF_0RD1LC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6828_14 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0LF_0RG0LE_0LC1LC_0RE0RA_1LF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LD_1RB0RF_0LG0RE_0RC1RC_0LE0LA_1RF0LA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6828_15 : ~halts (TM_from_str "1RB---_1RC1RE_1LD0LD_1RG1LE_1LC0RF_0RA0RB_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD0RD_1LG1RE_1RC0LF_0LA0LB_1RD1LG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6828_16 : ~halts (TM_from_str "1RB---_1RC1RF_0LD0LE_0RA1LC_1LB0RC_0RG0LD_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0RD0RE_0LA1RC_1RB0LC_0LG0RD_1RC0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6828_17 : ~halts (TM_from_str "1RB0LA_0LC0LD_1LB1RC_0LE1LA_1RF---_0RF1RG_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC0RD_1RB1LC_0RE1RA_1LF---_0LF1LG_1RD0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6828_18 : ~halts (TM_from_str "1RB0LA_0LC1RD_1LE0RD_0RB1RG_1LF1RF_1RC1RA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0RC1LD_1RE0LD_0LB1LG_1RF1LF_1LC1LA_0LC---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6828_19 : ~halts (TM_from_str "1RB0LA_0RC---_1LD0LF_0LE0RA_1RG0RB_1LC0RG_1RF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC---_1RD0RF_0RE0LA_1LG0LB_1RC0LG_1LF0LE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6828_20 : ~halts (TM_from_str "1RB0LA_0RC0RB_1RD0RD_1LE1RC_1LD0LF_0LG0LA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LB_1LD0LD_1RE1LC_1RD0RF_0RG0RA_---1RA") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6828_21 : ~halts (TM_from_str "1RB0LA_0RC0RD_1LC1LA_1RA1RE_1RF1RA_1LD0RG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LD_1RC1RA_1LA1LE_1LF1LA_1RD0LG_---0LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6828_22 : ~halts (TM_from_str "1RB0LA_0RC0RF_0LD1RD_1RE0RD_1LF0LG_1RA1LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LF_0RD1LD_1LE0LD_1RF0RG_1LA1RA_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6828_23 : ~halts (TM_from_str "1RB0LA_0RC0RF_1LD0LE_0LC1LA_1LA0LC_1RG---_0LB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LF_1RD0RE_0RC1RA_1RA0RC_1LG---_0RB1LC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6828_24 : ~halts (TM_from_str "1RB0LA_0RC1RD_0LD1RE_1LA1RG_0RF---_0RD0RF_0RD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LD_0RD1LE_1RA1LG_0LF---_0LD0LF_0LD1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
