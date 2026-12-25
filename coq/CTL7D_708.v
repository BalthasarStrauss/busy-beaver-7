(* CTL7D_708.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 708) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_708_00 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LE0LD_1LC1LC_1RA0LC_1LA1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RE0RD_1RC1RC_1LA0RC_1RA1LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_708_01 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LF0LD_1LA1LG_0LE0RC_1RA0LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RF0RD_1RA1RG_0RE0LC_1LA0RC_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_708_02 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LF0LD_1LA1LG_1RA0RC_1RA0LC_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RF0RD_1RA1RG_1LA0LC_1LA0RC_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_708_03 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LG1LD_1LE0LB_1RA0LA_1LB1RA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RG1RD_1RE0RB_1LA0RA_1RB1LA_---0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_708_04 : ~halts (TM_from_str "1RB0RF_1LC0RE_1LG1LD_1LE0LB_1RA0LA_1LB1RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1RG1RD_1RE0RB_1LA0RA_1RB1LA_---1LB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_708_05 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RD0LC_1RE1RG_1LF0RF_1RA0LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1LD0RC_1LE1LG_1RF0LF_1LA0RB_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_708_06 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RE0LD_1LB1LG_0LA0RA_1LA0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1LE0RD_1RB1RG_0RA0LA_1RA0LD_0RB---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_708_07 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RE0LD_1RC0LE_0LA0LF_1RA0RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1LE0RD_1LC0RE_0RA0RF_1LA0LG_0LD---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_708_08 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RF0LD_0RA0LG_0RB1RA_0LD0LF_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1LF0RD_0LA0RG_0LB1LA_0RD0RF_1RB---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_708_09 : ~halts (TM_from_str "1RB0RF_1LC0RE_1RG0LD_1RA0LC_0LF0LC_0RC---_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LE_1LG0RD_1LA0RC_0RF0RC_0LC---_1LA1LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_708_10 : ~halts (TM_from_str "1RB0RF_1LC0RF_---0LD_0LE1LG_0LF0RF_1RA0LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_---0RD_0RE1RG_0RF0LF_1LA0RG_1RF0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_708_11 : ~halts (TM_from_str "1RB0RF_1LC0RF_---0LD_0LE1LG_0RF1LB_1RA0LF_0LE1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_---0RD_0RE1RG_0LF1RB_1LA0RF_0RE1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_708_12 : ~halts (TM_from_str "1RB0RF_1LC0RF_---0LD_1LE0LB_1RF0RF_1RA0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_---0RD_1RE0RB_1LF0LF_1LA0RG_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_708_13 : ~halts (TM_from_str "1RB0RF_1LC0RF_---0LD_1LE1LE_1LF0RD_1RA0LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_---0RD_1RE1RE_1RF0LD_1LA0RG_1RF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_708_14 : ~halts (TM_from_str "1RB0RF_1LC0RF_---0LD_1LE1LE_1LF1LA_1RA0LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_---0RD_1RE1RE_1RF1RA_1LA0RG_1RF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_708_15 : ~halts (TM_from_str "1RB0RF_1LC0RF_---0LD_1LE1LG_0RE1LA_1RA0LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_---0RD_1RE1RG_0LE1RA_1LA0RG_1RF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_708_16 : ~halts (TM_from_str "1RB0RF_1LC0RF_---0LD_1LE1LG_0RE1LF_1RA0LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_---0RD_1RE1RG_0LE1RF_1LA0RG_1RF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_708_17 : ~halts (TM_from_str "1RB0RF_1LC0RF_---1LD_1RE0LB_1LA0LE_1RA0LG_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_---1RD_1LE0RB_1RA0RE_1LA0RG_1RF1RG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_708_18 : ~halts (TM_from_str "1RB0RF_1LC0RF_0LA1LD_1LE0LC_0RA1LG_1LC1RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_0RA1RD_1RE0RC_0LA1RG_1RC1LA_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_708_19 : ~halts (TM_from_str "1RB0RF_1LC0RF_0LA1LD_1LE0LC_0RB1LG_0LE1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_0RA1RD_1RE0RC_0LB1RG_0RE1LA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_708_20 : ~halts (TM_from_str "1RB0RF_1LC0RF_0LA1LD_1LE0LC_0RB1LG_0LE1RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_0RA1RD_1RE0RC_0LB1RG_0RE1LA_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_708_21 : ~halts (TM_from_str "1RB0RF_1LC0RF_0LA1LD_1LE0LC_0RB1LG_1LC1RA_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_0RA1RD_1RE0RC_0LB1RG_1RC1LA_1LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_708_22 : ~halts (TM_from_str "1RB0RF_1LC0RF_0LE0LD_1LC1LD_1LF0LG_1RA0RA_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_0RE0RD_1RC1RD_1RF0RG_1LA0LA_0RB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_708_23 : ~halts (TM_from_str "1RB0RF_1LC0RF_0LF0LD_0LE1LC_0LF0RD_1RA0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_0RF0RD_0RE1RC_0RF0LD_1LA0RG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_708_24 : ~halts (TM_from_str "1RB0RF_1LC0RF_0LF0LD_0LE1LC_0LF0RD_1RA0LG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_1RC0LF_0RF0RD_0RE1RC_0RF0LD_1LA0RG_0LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
