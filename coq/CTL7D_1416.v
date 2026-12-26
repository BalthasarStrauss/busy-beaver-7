(* CTL7D_1416.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1416) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1416_00 : ~halts (TM_from_str "1RB1RB_1LC0RA_1LD1LC_0RE1LF_0RA1RE_0LG0LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_1RD1RC_0LE1RF_0LA1LE_0RG0RB_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1416_01 : ~halts (TM_from_str "1RB1RB_1LC0RA_1LD1LC_0RE1LF_0RA1RE_1LG0LB_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_1RD1RC_0LE1RF_0LA1LE_1RG0RB_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1416_02 : ~halts (TM_from_str "1RB1RB_1LC0RA_1LD1LC_1RE0LF_0RA1RE_0LC0LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_1RD1RC_1LE0RF_0LA1LE_0RC0RG_---0LD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1416_03 : ~halts (TM_from_str "1RB1RB_1LC0RA_1LD1LC_1RE1LF_0RA1RE_0LC0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_1RD1RC_1LE1RF_0LA1LE_0RC0RG_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1416_04 : ~halts (TM_from_str "1RB1RB_1LC0RA_1LD1LC_1RE1LF_0RA1RE_0LC1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_1RD1RC_1LE1RF_0LA1LE_0RC1RG_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1416_05 : ~halts (TM_from_str "1RB1RB_1LC0RA_1LD1LC_1RE1LF_1LA1RE_0LC1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_1RD1RC_1LE1RF_1RA1LE_0RC1RG_---0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1416_06 : ~halts (TM_from_str "1RB1RB_1LC0RA_1RD1RC_1LE1RG_1RB0LF_1LE0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LA_1LD1LC_1RE1LG_1LB0RF_1RE0RE_1RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1416_07 : ~halts (TM_from_str "1RB1RB_1LC0RB_1RD0LC_1LE0RF_---0LF_1RA0LG_1RF1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LB_1LD0RC_1RE0LF_---0RF_1LA0RG_1LF1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1416_08 : ~halts (TM_from_str "1RB1RB_1LC0RC_1LF0RD_1RF1LE_0LD0LA_0RG0LE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LC_1RF0LD_1LF1RE_0RD0RA_0LG0RE_---1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1416_09 : ~halts (TM_from_str "1RB1RB_1LC0RC_1RA0RD_1RF1LE_0LD0LA_1RG0LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LC_1LA0LD_1LF1RE_0RD0RA_1LG0RD_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1416_10 : ~halts (TM_from_str "1RB1RB_1LC0RC_1RA0RD_1RF1LE_0LD0LA_1RG0LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LC_1LA0LD_1LF1RE_0RD0RA_1LG0RE_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1416_11 : ~halts (TM_from_str "1RB1RB_1LC0RC_1RA0RD_1RF1LE_0LD0LA_1RG1LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LC_1LA0LD_1LF1RE_0RD0RA_1LG1RD_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1416_12 : ~halts (TM_from_str "1RB1RB_1LC0RC_1RA0RD_1RF1LE_0LD0LA_1RG1LE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LC_1LA0LD_1LF1RE_0RD0RA_1LG1RE_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1416_13 : ~halts (TM_from_str "1RB1RB_1LC0RC_1RA0RD_1RF1LE_0LD0LA_1RG1RE_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LC_1LA0LD_1LF1RE_0RD0RA_1LG1LE_---0RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1416_14 : ~halts (TM_from_str "1RB1RB_1LC0RC_1RE0LD_0LB1LD_0LC1RF_1RG---_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LC_1LE0RD_0RB1RD_0RC1LF_1LG---_0LB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1416_15 : ~halts (TM_from_str "1RB1RB_1LC0RD_0LD0LC_1RE1LF_1RF---_0RG1LB_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LD_0RD0RC_1LE1RF_1LF---_0LG1RB_1LA0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1416_16 : ~halts (TM_from_str "1RB1RB_1LC0RD_0LG0LD_1LE0LF_1RF0RB_0LA0RE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LD_0RG0RD_1RE0RF_1LF0LB_0RA0LE_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1416_17 : ~halts (TM_from_str "1RB1RB_1LC0RD_1LD0LB_1RE1LC_1RF1RC_---0RG_0LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LD_1RD0RB_1LE1RC_1LF1LC_---0LG_0RB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1416_18 : ~halts (TM_from_str "1RB1RB_1LC0RD_1LD0LC_0LE1LD_1RF0LF_0RB1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LD_1RD0RC_0RE1RD_1LF0RF_0LB1RG_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1416_19 : ~halts (TM_from_str "1RB1RB_1LC0RD_1LF0LD_0RE0RA_1LB1LG_1LD0LE_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LD_1RF0RD_0LE0LA_1RB1RG_1RD0RE_1RA---") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1416_20 : ~halts (TM_from_str "1RB1RB_1LC0RE_1LF0LD_1RA0LC_1RF1RE_1LD0RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LE_1RF0RD_1LA0RC_1LF1LE_1RD0LG_---0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1416_21 : ~halts (TM_from_str "1RB1RB_1LC0RE_1LF0LD_1RA0LC_1RF1RE_1LD0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LE_1RF0RD_1LA0RC_1LF1LE_1RD0LG_---1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1416_22 : ~halts (TM_from_str "1RB1RB_1LC0RE_1RA1LD_0LC1LF_0RD1RA_1LG---_0LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LE_1LA1RD_0RC1RF_0LD1LA_1RG---_0RG0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1416_23 : ~halts (TM_from_str "1RB1RB_1LC0RE_1RA1LD_0LC1LF_0RD1RA_1LG---_1LB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LE_1LA1RD_0RC1RF_0LD1LA_1RG---_1RB0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1416_24 : ~halts (TM_from_str "1RB1RB_1LC0RE_1RB1LD_0LE0LC_1RA1LF_1RB0LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LB_1RC0LE_1LB1RD_0RE0RC_1LA1RF_1LB0RG_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
