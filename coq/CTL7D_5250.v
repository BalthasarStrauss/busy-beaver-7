(* CTL7D_5250.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5250) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5250_00 : ~halts (TM_from_str "1RB0LF_0LC1RE_1LA1LD_1LC0LG_1RA0RF_---1RE_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0RC1LE_1RA1RD_1RC0RG_1LA0LF_---1LE_1RE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5250_01 : ~halts (TM_from_str "1RB0LF_0RC0LB_1RD0RG_1RE---_1LF1RC_1RE1LA_0RF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RB_1LD0LG_1LE---_1RF1LC_1LE1RA_0LF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5250_02 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD1LA_1RE1RB_1LA1LB_0LC1LG_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD1RA_1LE1LB_1RA1RB_0RC1RG_1RA---") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5250_03 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0LG_1LE1RB_0LA---_0RE0LC_1RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA0RG_1RE1LB_0RA---_0LE0RC_1LF1LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5250_04 : ~halts (TM_from_str "1RB0LF_0RC1RD_1LA1LC_0LE1RG_---0RF_1LC1LA_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1LD_1RA1RC_0RE1LG_---0LF_1RC1RA_0LE1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5250_05 : ~halts (TM_from_str "1RB0LF_1LC0RC_0RA0LD_1LE---_0LF1LD_1LA1LG_1LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_0LA0RD_1RE---_0RF1RD_1RA1RG_1RF1RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5250_06 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LF1LA_---1RE_1RA1RG_0LA1RB_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1RF1RA_---1LE_1LA1LG_0RA1LB_1RE0LC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5250_07 : ~halts (TM_from_str "1RB0LF_1LC0RE_1RA0LD_1LE1RG_1RF0LG_0RC0RE_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_1LA0RD_1RE1LG_1LF0RG_0LC0LE_1RF---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5250_08 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB0RA_1LE0RD_0LA0LG_0RB1LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RD_1RB0LA_1RE0LD_0RA0RG_0LB1RB_---1RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5250_09 : ~halts (TM_from_str "1RB0LF_1RC0LD_1LB1RG_1LE0LB_1RA1LA_1RE0RF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RD_1RB1LG_1RE0RB_1LA1RA_1LE0LF_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5250_10 : ~halts (TM_from_str "1RB0LF_1RC0LE_1RD0RG_1LE1LF_1RC1LD_1RB1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RE_1LD0LG_1RE1RF_1LC1RD_1LB1LE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5250_11 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RA_0LA0LE_0LG1LD_0RE---_0RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD0LA_0RA0RE_0RG1RD_0LE---_0LD0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5250_12 : ~halts (TM_from_str "1RB0LF_1RC0RG_0LD1RE_1RF0LC_1LA---_0RE1RC_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_0RD1LE_1LF0RC_1RA---_0LE1LC_0LA1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5250_13 : ~halts (TM_from_str "1RB0LF_1RC0RG_1LD0RD_0RF1RE_1LA1LC_0LE0LA_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1RD0LD_0LF1LE_1RA1RC_0RE0RA_0LA---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5250_14 : ~halts (TM_from_str "1RB0LF_1RC1RF_1RD0LC_1LE1RG_1LA1LE_1LD0RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LF_1LD0RC_1RE1LG_1RA1RE_1RD0LB_---1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5250_15 : ~halts (TM_from_str "1RB0LG_0LC1LF_1LA1RD_0LE---_1RC0RF_1RE0LF_0LF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC1RF_1RA1LD_0RE---_1LC0LF_1LE0RF_0RF0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5250_16 : ~halts (TM_from_str "1RB0LG_0RC0RC_1LD0RE_1LE0LF_1LA1RC_0LA---_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LC_1RD0LE_1RE0RF_1RA1LC_0RA---_0RB1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5250_17 : ~halts (TM_from_str "1RB0LG_0RC0RC_1LD1RE_1RE0LE_1RB1LF_---1LA_0LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LC_1RD1LE_1LE0RE_1LB1RF_---1RA_0RD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5250_18 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LA1RA_1LE0RA_1LF---_0LA1LB_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_1RA1LA_1RE0LA_1RF---_0RA1RB_1RE0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5250_19 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD0RG_0LA0LE_0LF0RE_1LD0LA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD0LG_0RA0RE_0RF0LE_1RD0RA_1LB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5250_20 : ~halts (TM_from_str "1RB0LG_1RC0RA_1LD1LC_1LA0LE_1LC0LF_1RA---_0RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LA_1RD1RC_1RA0RE_1RC0RF_1LA---_0LF1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5250_21 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LB0LF_1LA1LE_1LF0LB_0LD0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LD_1RB0RF_1RA1RE_1RF0RB_0RD0LA_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5250_22 : ~halts (TM_from_str "1RB0LG_1RC0RF_1LD0RA_0LA0LE_0LF1LD_1RB0LA_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_1RD0LA_0RA0RE_0RF1RD_1LB0RA_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5250_23 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD0RA_1RB0LE_---1LF_0RF0LC_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD0LA_1LB0RE_---1RF_0LF0RC_1RA1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5250_24 : ~halts (TM_from_str "1RB0RA_0LC0LG_1LF1LD_0RE1LE_---1RF_1RA1LB_0LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0RG_1RF1RD_0LE1RE_---1LF_1LA1RB_0RC1LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
