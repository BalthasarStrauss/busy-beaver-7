(* CTL7D_6026.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6026) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6026_00 : ~halts (TM_from_str "1RB---_1LC1RB_1RC1RD_1RF1LE_1LC0LE_0RG1LB_0RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LB_1LC1LD_1LF1RE_1RC0RE_0LG1RB_0LD1LA") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6026_01 : ~halts (TM_from_str "1RB---_1LC1RC_0LG0LD_1RE0LD_0RF0RE_0LB1RG_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LC_0RG0RD_1LE0RD_0LF0LE_0RB1LG_0LE1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6026_02 : ~halts (TM_from_str "1RB---_1LC1RE_0LD0LC_0RE1LF_0RA1RE_1RE0LG_0LC0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0RD0RC_0LE1RF_0LA1LE_1LE0RG_0RC0LD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6026_03 : ~halts (TM_from_str "1RB---_1LC1RE_0RF1LD_0RB0LG_1RG1RD_0RE1RA_0LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_0LF1RD_0LB0RG_1LG1LD_0LE1LA_0RF0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6026_04 : ~halts (TM_from_str "1RB---_1LC1RE_1RD1LD_0RE0LF_1RA1RF_1RA0LG_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LE_1LD1RD_0LE0RF_1LA1LF_1LA0RG_0LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6026_05 : ~halts (TM_from_str "1RB---_1RC0LD_0RD1RG_1LD1LE_0LA1RF_0RB0RF_1LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RD_0LD1LG_1RD1RE_0RA1LF_0LB0LF_1RB0RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6026_06 : ~halts (TM_from_str "1RB---_1RC0LE_0LD0RG_0LA0RE_1LF0LG_1LG0RF_0RC1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RE_0RD0LG_0RA0LE_1RF0RG_1RG0LF_0LC1RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6026_07 : ~halts (TM_from_str "1RB---_1RC0LF_1RD1RB_0LE1RE_0RA1LB_0RB0LG_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1LD1LB_0RE1LE_0LA1RB_0LB0RG_0RB0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6026_08 : ~halts (TM_from_str "1RB---_1RC0RA_0RD1RG_0LE0LD_1LF0RA_0RB1LD_0LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LA_0LD1LG_0RE0RD_1RF0LA_0LB1RD_0RF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6026_09 : ~halts (TM_from_str "1RB---_1RC0RG_1LD0RG_0LB1LE_0LD0LF_1RB1LA_0RB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LG_1RD0LG_0RB1RE_0RD0RF_1LB1RA_0LB0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6026_10 : ~halts (TM_from_str "1RB---_1RC1LC_1LB0RD_1RE0RE_1RG0LF_1LA1LG_1LF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RC_1RB0LD_1LE0LE_1LG0RF_1RA1RG_1RF0RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6026_11 : ~halts (TM_from_str "1RB---_1RC1RA_1LD0RB_0RC0LE_1LG0RF_1RF1LD_0LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1RD0LB_0LC0RE_1RG0LF_1LF1RD_0RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6026_12 : ~halts (TM_from_str "1RB---_1RC1RA_1RD0LG_1RE0LF_1LD0RB_0LB1LC_1LE1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LA_1LD0RG_1LE0RF_1RD0LB_0RB1RC_1RE1RD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6026_13 : ~halts (TM_from_str "1RB---_1RC1RE_1LD1RB_1RC0LE_0RA0LF_1LB0LG_0LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LE_1RD1LB_1LC0RE_0LA0RF_1RB0RG_0RD1RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6026_14 : ~halts (TM_from_str "1RB---_1RC1RF_0LD1RE_0RB1LE_1RG1LD_1RE0LC_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1LF_0RD1LE_0LB1RE_1LG1RD_1LE0RC_1LA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6026_15 : ~halts (TM_from_str "1RB0LA_0RC0RG_0LD1RF_1LE1RE_1RD0LA_1LC0RB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC0LG_0RD1LF_1RE1LE_1LD0RA_1RC0LB_1LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6026_16 : ~halts (TM_from_str "1RB0LA_0RC1RC_1LD1RB_0LE---_0RG0LF_1LE1LA_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_0LC1LC_1RD1LB_0RE---_0LG0RF_1RE1RA_0LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6026_17 : ~halts (TM_from_str "1RB0LA_1LC0LB_0RD1LA_1RE0RC_0RF0RF_1RG0LC_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0RB_0LD1RA_1LE0LC_0LF0LF_1LG0RC_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6026_18 : ~halts (TM_from_str "1RB0LA_1LC0RF_1RA1RD_1RC0LE_0LB1LF_0RG1LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC0LF_1LA1LD_1LC0RE_0RB1RF_0LG1RE_---1LD") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6026_19 : ~halts (TM_from_str "1RB0LA_1LC1RE_0LA0LD_0RE1LF_0RB1LC_0LG---_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LE_0RA0RD_0LE1RF_0LB1RC_0RG---_1LE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6026_20 : ~halts (TM_from_str "1RB0LB_0LC0LF_1LD0RC_1RE0RC_1LA1RD_---1LG_1LC0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0RF_1RD0LC_1LE0LC_1RA1LD_---1RG_1RC0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6026_21 : ~halts (TM_from_str "1RB0LB_0LC0RD_---0RD_1RE1RD_1LF1LB_0LA0LG_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LD_---0LD_1LE1LD_1RF1RB_0RA0RG_0LE0RF") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6026_22 : ~halts (TM_from_str "1RB0LB_0LC1RG_1LG0LD_1RE1LC_1RF---_1RC0RE_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1LG_1RG0RD_1LE1RC_1LF---_1LC0LE_1LA0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6026_23 : ~halts (TM_from_str "1RB0LB_0RC1RG_0LD0LC_1LE0RG_0RF0LE_1LC0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1LG_0RD0RC_1RE0LG_0LF0RE_1RC0LG_1LA---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6026_24 : ~halts (TM_from_str "1RB0LB_1LC0LA_1RD1LA_1RA0RE_1RF---_1RD1LG_0LD0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RA_1LD1RA_1LA0LE_1LF---_1LD1RG_0RD0LG") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
