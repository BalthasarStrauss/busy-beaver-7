(* CTL7D_1651.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1651) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1651_00 : ~halts (TM_from_str "1RB0RG_0RC0RD_1LA1RE_1LE0RE_0LF0RG_1RA0LA_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LD_1RA1LE_1RE0LE_0RF0LG_1LA0RA_0RE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1651_01 : ~halts (TM_from_str "1RB0RG_0RC0RF_0RD1RF_1LE---_1LF0LF_0RG0LE_1LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC0LF_0LD1LF_1RE---_1RF0RF_0LG0RE_1RD1LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1651_02 : ~halts (TM_from_str "1RB0RG_0RC1LC_1LD0RD_1RE1RF_1RA1LF_1LE0LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1RC_1RD0LD_1LE1LF_1LA1RF_1RE0RE_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1651_03 : ~halts (TM_from_str "1RB0RG_0RC1RA_0LD0LE_1LE0RD_0LF1LC_0RA0LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LA_0RD0RE_1RE0LD_0RF1RC_0LA0RE_0LB---") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1651_04 : ~halts (TM_from_str "1RB0RG_0RC1RD_1LD1LC_0RE0RF_1RA1LF_1LE0LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LD_1RD1RC_0LE0LF_1LA1RF_1RE0RE_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1651_05 : ~halts (TM_from_str "1RB0RG_0RC1RE_1LD0LF_1LE1LD_1RF0LE_1RC0RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0LC1LE_1RD0RF_1RE1RD_1LF0RE_1LC0LA_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1651_06 : ~halts (TM_from_str "1RB0RG_1LB0LC_1LD0LA_1LE1LA_0LF0RC_1RG---_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB0RC_1RD0RA_1RE1RA_0RF0LC_1LG---_1LA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1651_07 : ~halts (TM_from_str "1RB0RG_1LB1RC_1RF1LD_---0LE_1RC0LC_0LA1LA_1LF1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RB1LC_1LF1RD_---0RE_1LC0RC_0RA1RA_1RF1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1651_08 : ~halts (TM_from_str "1RB0RG_1LC---_1RD1RC_0LE1RA_1LF1RE_0LA1LD_1LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC---_1LD1LC_0RE1LA_1RF1LE_0RA1RD_1RE0LD") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1651_09 : ~halts (TM_from_str "1RB0RG_1LC0LA_0LD1LB_0RE0LC_1RF---_1RA1RF_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RA_0RD1RB_0LE0RC_1LF---_1LA1LF_1LD0LB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1651_10 : ~halts (TM_from_str "1RB0RG_1LC0LF_1RD0LC_0LE1RE_1RF1LC_0RA0RB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0RF_1LD0RC_0RE1LE_1LF1RC_0LA0LB_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1651_11 : ~halts (TM_from_str "1RB0RG_1LC0RC_0RF0LD_0RE1LD_1LC0LA_---1LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_0LF0RD_0LE1RD_1RC0RA_---1RG_1LA0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1651_12 : ~halts (TM_from_str "1RB0RG_1LC0RC_1LD0LD_1RE0LC_1RF0RD_1RA0RC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LC_1RD0RD_1LE0RC_1LF0LD_1LA0LC_0RD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1651_13 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LD0LC_1RD0LB_1LF1RA_0LA---_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_0RD0RC_1LD0RB_1RF1LA_0RA---_1RA0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1651_14 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LE0LD_0LC1LD_0RF0LA_1RA1RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LE_0RE0RD_0RC1RD_0LF0RA_1LA1LE_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1651_15 : ~halts (TM_from_str "1RB0RG_1LC0RF_1LD0LB_1RE0LC_1LB0RD_0LB1RA_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC0LF_1RD0RB_1LE0RC_1RB0LD_0RB1LA_1LD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1651_16 : ~halts (TM_from_str "1RB0RG_1LC1LB_1LE1RD_0LB1LD_1RF1LB_---0RA_0RB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RB_1RE1LD_0RB1RD_1LF1RB_---0LA_0LB1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1651_17 : ~halts (TM_from_str "1RB0RG_1LC1LC_1LG1RD_0RC1LE_---0LF_1RD0LD_1LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RC_1RG1LD_0LC1RE_---0RF_1LD0RD_1RA0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1651_18 : ~halts (TM_from_str "1RB0RG_1LC1LE_0RD0LB_1RF1RA_0LC0LF_1LC1RC_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1RE_0LD0RB_1LF1LA_0RC0RF_1RC1LC_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1651_19 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RD0LC_1LE0RB_---0LF_0LB0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1LD0RC_1RE0LB_---0RF_0RB0RF_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1651_20 : ~halts (TM_from_str "1RB0RG_1LC1RA_1RD0LC_1LE0RB_0LA0LF_0LB0LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LA_1LD0RC_1RE0LB_0RA0RF_0RB0RF_0LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1651_21 : ~halts (TM_from_str "1RB0RG_1LC1RE_1LD0LC_1RD1LB_1RF0RB_1RA1RA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LE_1RD0RC_1LD1RB_1LF0LB_1LA1LA_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1651_22 : ~halts (TM_from_str "1RB0RG_1LC1RF_1LD0LC_0LE0LF_1LA0RA_1RA1LD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1RD0RC_0RE0RF_1RA0LA_1LA1RD_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1651_23 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE0LD_0RE0LC_0LB0RC_1RA0LB_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LE0RD_0LE0RC_0RB0LC_1LA0RB_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1651_24 : ~halts (TM_from_str "1RB0RG_1LC1RF_1RE1LD_0LE1LC_0RA0LC_1RE1RF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_1RC1LF_1LE1RD_0RE1RC_0LA0RC_1LE1LF_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
