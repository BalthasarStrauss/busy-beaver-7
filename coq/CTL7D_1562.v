(* CTL7D_1562.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1562) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1562_00 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RA1LC_1LE0RD_0LF1RG_1LF0LB_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_0LA1RC_1RE0LD_0RF1LG_1RF0RB_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1562_01 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RD0LC_1LA1LG_1LF1RE_1RB1LD_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_0LD0RC_1RA1RG_1RF1LE_1LB1RD_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1562_02 : ~halts (TM_from_str "1RB1RD_1LC0RE_0RF0LD_1RE1LC_1RA1LF_---0LG_1LA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_0LF0RD_1LE1RC_1LA1RF_---0RG_1RA0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1562_03 : ~halts (TM_from_str "1RB1RD_1LC0RE_1LA0LD_1RE1LF_1RA1LG_0RG0LD_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_1RA0RD_1LE1RF_1LA1RG_0LG0RD_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1562_04 : ~halts (TM_from_str "1RB1RD_1LC0RE_1LC0LD_1RE0LF_1RA1LG_1LA1RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_1RC0RD_1LE0RF_1LA1RG_1RA1LC_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1562_05 : ~halts (TM_from_str "1RB1RD_1LC0RE_1LD0LC_1RB0LD_1RF---_1RG1RF_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_1RD0RC_1LB0RD_1LF---_1LG1LF_0LA1LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1562_06 : ~halts (TM_from_str "1RB1RD_1LC0RE_1LD1LB_0RE0RF_0RA0LE_1LA0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_1RD1RB_0LE0LF_0LA0RE_1RA0RG_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1562_07 : ~halts (TM_from_str "1RB1RD_1LC0RE_1LD1LB_0RE0RF_0RA1RB_1LA0LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_1RD1RB_0LE0LF_0LA1LB_1RA0RG_1RF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1562_08 : ~halts (TM_from_str "1RB1RD_1LC0RE_1LD1LC_1RA0LB_1RF0RC_1RG0RD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_1RD1RC_1LA0RB_1LF0LC_1LG0LD_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1562_09 : ~halts (TM_from_str "1RB1RD_1LC0RE_1LF0LD_1LE1RG_0RA0LC_0LE1RF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_1RF0RD_1RE1LG_0LA0RC_0RE1LF_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1562_10 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RA0LB_0RA0LG_1RF---_1LD0LF_0LF0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_1LA0RB_0LA0RG_1LF---_1RD0RF_0RF0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1562_11 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RA0LB_0RA1LE_1RF0RG_1LD0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_1LA0RB_0LA1RE_1LF0LG_1RD0RF_---0LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1562_12 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RA0RD_0RA0LE_1LF0RF_0LB1RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_1LA0LD_0LA0RE_1RF0LF_0RB1LG_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1562_13 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RB0LD_1RE0LF_1RA1LG_1LC1RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_1LB0RD_1LE0RF_1LA1RG_1RC1LB_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1562_14 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RB0LD_1RE0LF_1RA1LG_1LC1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_1LB0RD_1LE0RF_1LA1RG_1RC1LF_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1562_15 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RB1LD_1LA0LC_1RA0RF_0RG0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_1LB1RD_1RA0RC_1LA0LF_0LG0RE_---0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1562_16 : ~halts (TM_from_str "1RB1RD_1LC0RE_1RG1LD_1LE0LA_0LF0LC_0RC---_1RB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LE_1LG1RD_1RE0RA_0RF0RC_0LC---_1LB0LB") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1562_17 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LA0RD_1LF1LE_0LD---_1RB1RG_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_0RA0LD_1RF1RE_0RD---_1LB1LG_0LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1562_18 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LD0LC_0LE1LF_1RE1LA_1LC1RG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_0RD0RC_0RE1RF_1LE1RA_1RC1LG_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1562_19 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LD0LC_1LE1RB_0LF1LD_0RA0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_0RD0RC_1RE1LB_0RF1RD_0LA0RG_0LA---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1562_20 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LD0LC_1LE1RB_0LF1LD_0RA1LG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_0RD0RC_1RE1LB_0RF1RD_0LA1RG_0LD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1562_21 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LD0LC_1LE1RB_0LF1LG_0RA1RB_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_0RD0RC_1RE1LB_0RF1RG_0LA1LB_1RE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1562_22 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LE0LD_0LB0LC_1RE1RA_1RB1RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_0RE0RD_0RB0RC_1LE1LA_1LB1LG_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1562_23 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LE0LD_0LB0LC_1RE1RA_1RB1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_0RE0RD_0RB0RC_1LE1LA_1LB1LG_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1562_24 : ~halts (TM_from_str "1RB1RD_1LC0RF_0LE1LD_0RA0RB_---0LF_1LA0RG_1LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LD_1RC0LF_0RE1RD_0LA0LB_---0RF_1RA0LG_1RB1RF") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
