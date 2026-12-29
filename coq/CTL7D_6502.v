(* CTL7D_6502.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6502) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6502_00 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LC1RD_---0LA_1LA1LE_0RG1RB_1LE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RC1LD_---0RA_1RA1RE_0LG1LB_1RE0RE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6502_01 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_1LE1RE_0LA0RD_0LA0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LA_1RE1LE_0RA0LD_0RA0LG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6502_02 : ~halts (TM_from_str "1RB0LE_1RC0RF_1LD0RA_1LE1RE_0LA0RD_1RD0RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1RD0LA_1RE1LE_0RA0LD_1LD0LG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6502_03 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD0RA_1LE---_1RC0LB_1LF1LG_0RG0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_1RD0LA_1RE---_1LC0RB_1RF1RG_0LG0RD") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6502_04 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RE0RD_0RF1RC_0LA1RG_1LA1LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LB_1LE0LD_0LF1LC_0RA1LG_1RA1RF_---0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6502_05 : ~halts (TM_from_str "1RB0LF_1RC---_1RD1LA_1LE0RA_1RF0LE_0RG0RD_0LD1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC---_1LD1RA_1RE0LA_1LF0RE_0LG0LD_0RD1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6502_06 : ~halts (TM_from_str "1RB0LF_1RC0LA_1LD0RA_1RD1LE_1LB0LD_0RE0LG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RA_1RD0LA_1LD1RE_1RB0RD_0LE0RG_0LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6502_07 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1LG_1RA1LE_---0LC_1RD0RA_1RC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1RG_1LA1RE_---0RC_1LD0LA_1LC1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6502_08 : ~halts (TM_from_str "1RB0LG_1LC0LC_1RD1LB_0LA0RE_1RA0RF_1RB1LC_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0RC_1LD1RB_0RA0LE_1LA0LF_1LB1RC_---1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6502_09 : ~halts (TM_from_str "1RB0LG_1LC0RD_1RD0LC_0LE0RB_1RF1LA_1LF0LB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LD_1LD0RC_0RE0LB_1LF1RA_1RF0RB_---0RB") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6502_10 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RF0LD_1LA1RE_0LC0RB_1LG1LD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC0LE_1LF0RD_1RA1LE_0RC0LB_1RG1RD_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6502_11 : ~halts (TM_from_str "1RB0RA_0RC0RE_1LD1LG_0LE1LC_1LF1LD_1RA0LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LE_1RD1RG_0RE1RC_1RF1RD_1LA0RC_0RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6502_12 : ~halts (TM_from_str "1RB0RA_1RC0LG_1LD1RD_0RA0RE_---1RF_1LG0LG_0RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RG_1RD1LD_0LA0LE_---1LF_1RG0RG_0LC0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6502_13 : ~halts (TM_from_str "1RB0RB_0RC0RE_0LD1LG_1LE---_0RG0LF_0RC0LF_1LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_0LC0LE_0RD1RG_1RE---_0LG0RF_0LC0RF_1RC1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6502_14 : ~halts (TM_from_str "1RB0RB_1LC1RA_0LD1LA_0RE0LA_1RF1RG_---1RD_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_0RD1RA_0LE0RA_1LF1LG_---1LD_0LB0LA") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6502_15 : ~halts (TM_from_str "1RB0RC_1RC1RG_1LD0LE_---0RC_1LF0RA_1LB0LF_0RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LC_1LC1LG_1RD0RE_---0LC_1RF0LA_1RB0RF_0LE1RA") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6502_16 : ~halts (TM_from_str "1RB0RD_0LC0LF_1RF1LD_0LE1RE_0RC0LF_1LE1RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0RC0RF_1LF1RD_0RE1LE_0LC0RF_1RE1LG_0LA---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6502_17 : ~halts (TM_from_str "1RB0RD_0RC0RA_1RD0RE_1LE0LB_0LG1LF_0RG---_0LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC0LA_1LD0LE_1RE0RB_0RG1RF_0LG---_0RA1RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6502_18 : ~halts (TM_from_str "1RB0RD_0RC1RF_1LD0LG_0LE0LC_1LA0LF_0RB1RF_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LF_1RD0RG_0RE0RC_1RA0RF_0LB1LF_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6502_19 : ~halts (TM_from_str "1RB0RD_0RC1RG_1LD1RA_0LE0RD_1RB0LF_0LB1LE_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_0LC1LG_1RD1LA_0RE0LD_1LB0RF_0RB1RE_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6502_20 : ~halts (TM_from_str "1RB0RD_1LC0LE_1RA0LB_0RC0LC_1RB0LF_1LG0RC_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC0RE_1LA0RB_0LC0RC_1LB0RF_1RG0LC_0LF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6502_21 : ~halts (TM_from_str "1RB0RE_0RC1RB_0RD1RB_1LE0LG_0LF0LD_1LA0LB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LB_0LD1LB_1RE0RG_0RF0RD_1RA0RB_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6502_22 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA0LD_1RE1LF_1RC---_0RG0LB_0RF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1LA0RD_1LE1RF_1LC---_0LG0RB_0LF1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6502_23 : ~halts (TM_from_str "1RB0RF_0LC1RC_1LE0RD_1LA0RA_1RD0LB_---1RG_0LD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LC_1RE0LD_1RA0LA_1LD0RB_---1LG_0RD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 3 3 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6502_24 : ~halts (TM_from_str "1RB0RF_0LC1RG_1RE0LD_1LC1LD_1LA1RE_0RD1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LF_0RC1LG_1LE0RD_1RC1RD_1RA1LE_0LD1LA_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
