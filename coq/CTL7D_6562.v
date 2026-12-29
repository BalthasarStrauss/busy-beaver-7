(* CTL7D_6562.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6562) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6562_00 : ~halts (TM_from_str "1RB0RF_1LC1RE_1LD1LC_0RE0LC_1LF1RE_1RG1RA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC1LE_1RD1RC_0LE0RC_1RF1LE_1LG1LA_0LA---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6562_01 : ~halts (TM_from_str "1RB0RF_1RC0LB_1LD1RE_1LF1LB_0RG0RC_---1LE_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0RB_1RD1LE_1RF1RB_0LG0LC_---1RE_1LA1RB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6562_02 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD0RG_1RE1RG_1LF0LE_1RB1LE_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1LC0LA_1LD0LG_1LE1LG_1RF0RE_1LB1RE_---0LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6562_03 : ~halts (TM_from_str "1RB0RG_0RC0LE_1LD1RD_1LB0RA_1LF0LC_0RD1LD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1RD1LD_1RB0LA_1RF0RC_0LD1RD_1LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6562_04 : ~halts (TM_from_str "1RB0RG_0RC0LE_1RD0LF_0LE1RA_0LB1LE_1RB---_1RC0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0RE_1LD0RF_0RE1LA_0RB1RE_1LB---_1LC0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6562_05 : ~halts (TM_from_str "1RB0RG_0RC0RA_1RD0RE_1RE0LB_0LF1LE_0LA1LE_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LA_1LD0LE_1LE0RB_0RF1RE_0RA1RE_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6562_06 : ~halts (TM_from_str "1RB0RG_0RC0RB_1LD1RE_1LE---_0RF0LF_1LG1LD_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LB_1RD1LE_1RE---_0LF0RF_1RG1RD_1LA1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6562_07 : ~halts (TM_from_str "1RB0RG_1LC0LE_0LG0LD_1RA0LF_---1RD_0RG1LA_1RD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RE_0RG0RD_1LA0RF_---1LD_0LG1RA_1LD0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6562_08 : ~halts (TM_from_str "1RB0RG_1LC1LB_---0LD_0RE1LD_1RF0LA_1RA1RE_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_---0RD_0LE1RD_1LF0RA_1LA1LE_1LA0RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6562_09 : ~halts (TM_from_str "1RB0RG_1LC1RA_---1LD_0LE0RC_1LF1LG_0RB0LA_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_---1RD_0RE0LC_1RF1RG_0LB0RA_0RE1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6562_10 : ~halts (TM_from_str "1RB0RG_1RC0RD_1LD0LD_0RF1RE_1LE1LC_0LC1RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LD_1RD0RD_0LF1LE_1RE1RC_0RC1LA_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6562_11 : ~halts (TM_from_str "1RB0RG_1RC0RE_1LD0LC_0RB1LC_0LD1RF_0RA1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_1RD0RC_0LB1RC_0RD1LF_0LA1LF_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6562_12 : ~halts (TM_from_str "1RB0RG_1RC0RE_1RD0LA_1LE0LF_0RA0LF_1RA0LD_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1LC0LE_1LD0RA_1RE0RF_0LA0RF_1LA0RD_1RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6562_13 : ~halts (TM_from_str "1RB1LA_1RC1LG_1RD0RA_1LE---_1LF1RE_1LB0LF_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1LC1RG_1LD0LA_1RE---_1RF1LE_1RB0RF_1RA0LF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6562_14 : ~halts (TM_from_str "1RB1LC_0LA0RC_1RD0LG_1RF1LE_---1LD_0LC0RB_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA0LC_1LD0RG_1LF1RE_---1RD_0RC0LB_1RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6562_15 : ~halts (TM_from_str "1RB1LC_0LA1RD_1LD0LC_0RB1RE_0RF0LA_1LC0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RA1LD_1RD0RC_0LB1LE_0LF0RA_1RC0LG_1LD---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6562_16 : ~halts (TM_from_str "1RB1LC_0LC0RG_0LE0LD_1LE0RD_1RF1LA_1RD0LE_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0RC0LG_0RE0RD_1RE0LD_1LF1RA_1LD0RE_1LF---") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6562_17 : ~halts (TM_from_str "1RB1LC_1LC0LD_---1RB_1LG0RE_1LF0RD_0LD0LA_1RE0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0RD_---1LB_1RG0LE_1RF0LD_0RD0RA_1LE0RG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6562_18 : ~halts (TM_from_str "1RB1LC_1LC1RD_0LA1LA_1LF1RE_1LA0RD_1RF0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LD_0RA1RA_1RF1LE_1RA0LD_1LF0LG_---1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6562_19 : ~halts (TM_from_str "1RB1LC_1RC0RB_0LD0RA_0LG1LE_0LF0LF_1LA0LB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LB_0RD0LA_0RG1RE_0RF0RF_1RA0RB_---1LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6562_20 : ~halts (TM_from_str "1RB1LD_0RC0LA_1LD0RG_1LE0LD_1RF1RB_0LA0LC_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RA_1RD0LG_1RE0RD_1LF1LB_0RA0RC_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6562_21 : ~halts (TM_from_str "1RB1LD_1LC1RC_1RE0LD_1LC0LA_1RD0RF_0RC0RG_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LC_1LE0RD_1RC0RA_1LD0LF_0LC0LG_1LA---") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6562_22 : ~halts (TM_from_str "1RB1LD_1LC1RE_1LD0LC_1RB1RF_0RD---_1RA1LG_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LE_1RD0RC_1LB1LF_0LD---_1LA1RG_0LC0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6562_23 : ~halts (TM_from_str "1RB1LD_1LC1RF_1LA1RC_0LG0LE_0LC0RA_1RE0RB_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_1RA1LC_0RG0RE_0RC0LA_1LE0LB_---0RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6562_24 : ~halts (TM_from_str "1RB1LD_1RC---_1RD1RE_1LC0LF_0RG0LA_1LC0RB_1LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC---_1LD1LE_1RC0RF_0LG0RA_1RC0LB_1RF0LB") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
