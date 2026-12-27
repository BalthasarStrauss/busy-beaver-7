(* CTL7D_4210.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4210) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4210_00 : ~halts (TM_from_str "1RB0RE_0RC---_0RD0LG_1LD1RE_1RA0LF_1RC0LE_0RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC---_0LD0RG_1RD1LE_1LA0RF_1LC0RE_0LF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4210_01 : ~halts (TM_from_str "1RB0RE_0RC0LA_1LD1LF_1LE0LC_1RA0LD_1LG---_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RA_1RD1RF_1RE0RC_1LA0RD_1RG---_1LE0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4210_02 : ~halts (TM_from_str "1RB0RE_0RC0LD_1LD1LE_1LE0LF_1RA0LD_0LG0LB_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RD_1RD1RE_1RE0RF_1LA0RD_0RG0RB_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4210_03 : ~halts (TM_from_str "1RB0RE_0RC0LF_0LD0RA_1LE1LD_1RG0RB_0LC---_1LD1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RF_0RD0LA_1RE1RD_1LG0LB_0RC---_1RD1LE") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4210_04 : ~halts (TM_from_str "1RB0RE_0RC0LF_0LD1LE_1LE0RC_1RA0LB_1LG1LD_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0RF_0RD1RE_1RE0LC_1LA0RB_1RG1RD_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4210_05 : ~halts (TM_from_str "1RB0RE_0RC0RF_1LD0RA_1LE0LC_1RA0LD_1RG---_1LD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC0LF_1RD0LA_1RE0RC_1LA0RD_1LG---_1RD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4210_06 : ~halts (TM_from_str "1RB0RE_0RC1LE_1RD0RE_1LD1LE_1LF0LA_1LA0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RE_1LD0LE_1RD1RE_1RF0RA_1RA0RG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4210_07 : ~halts (TM_from_str "1RB0RE_0RC1LE_1RD0RE_1LD1LE_1LF0LA_1LC0LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1RE_1LD0LE_1RD1RE_1RF0RA_1RC0RG_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4210_08 : ~halts (TM_from_str "1RB0RE_0RC1RA_1RD0LB_1LE1LF_1RA0LD_1LG0LE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LA_1LD0RB_1RE1RF_1LA0RD_1RG0RE_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4210_09 : ~halts (TM_from_str "1RB0RE_0RC1RF_1LD0RG_0LE---_1RA0LF_1RA0LG_1LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LF_1RD0LG_0RE---_1LA0RF_1LA0RG_1RF1LD") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4210_10 : ~halts (TM_from_str "1RB0RE_0RC1RG_1LC1RD_1LD1LE_1RB0LF_1RA0LE_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_0LC1LG_1RC1LD_1RD1RE_1LB0RF_1LA0RE_---0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4210_11 : ~halts (TM_from_str "1RB0RE_1LB0LC_1RD1LC_0RA0LF_1LB1RF_0RG1RE_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RB0RC_1LD1RC_0LA0RF_1RB1LF_0LG1LE_---0LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4210_12 : ~halts (TM_from_str "1RB0RE_1LC---_0LE1LD_1RA0LG_1RA0RF_0LC0LG_1RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_0RE1RD_1LA0RG_1LA0LF_0RC0RG_1LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4210_13 : ~halts (TM_from_str "1RB0RE_1LC---_1RF0LD_1RE0LG_1LF1RC_1RA1RF_0LE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC---_1LF0RD_1LE0RG_1RF1LC_1LA1LF_0RE1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4210_14 : ~halts (TM_from_str "1RB0RE_1LC0LB_0RA1LD_0LB1LD_0LF0RF_1RG0RD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RB_0LA1RD_0RB1RD_0RF0LF_1LG0LD_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4210_15 : ~halts (TM_from_str "1RB0RE_1LC0LF_1RF1LD_1RA1LB_0LD1RA_0LG0RE_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RF_1LF1RD_1LA1RB_0RD1LA_0RG0LE_---1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4210_16 : ~halts (TM_from_str "1RB0RE_1LC0LG_1LD0LC_0LE1LB_1RF0LC_0RA0RB_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0RG_1RD0RC_0RE1RB_1LF0RC_0LA0LB_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4210_17 : ~halts (TM_from_str "1RB0RE_1LC0RA_1LD1LC_1LE1LG_1RA0LF_1LG---_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LA_1RD1RC_1RE1RG_1LA0RF_1RG---_1RB0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4210_18 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LA1LD_1RA0LF_0RG1RF_1RD0LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1RA1RD_1LA0RF_0LG1LF_1LD0RD_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4210_19 : ~halts (TM_from_str "1RB0RE_1LC0RD_1LD0LC_0LE0RG_1RF0LE_1RA1RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1RD0RC_0RE0LG_1LF0RE_1LA1LE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4210_20 : ~halts (TM_from_str "1RB0RE_1LC0RD_1RA1LD_0RE0LF_0LC1RF_1RG0LD_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LD_1LA1RD_0LE0RF_0RC1LF_1LG0RD_1LA---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4210_21 : ~halts (TM_from_str "1RB0RE_1LC0RF_0LG1LD_1LE0LC_0LF1LF_1RA1LE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC0LF_0RG1RD_1RE0RC_0RF1RF_1LA1RE_---0RE") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4210_22 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB0LC_0LC1RF_1RG0RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB0RC_0RC1LF_1LG0LA_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4210_23 : ~halts (TM_from_str "1RB0RE_1LC1LD_---1RB_1LA0LE_1RF0LF_0RG0LC_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RD_---1LB_1RA0RE_1LF0RF_0LG0RC_1RD1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4210_24 : ~halts (TM_from_str "1RB0RE_1LC1LF_1LD0LC_0RE0LB_1RA1RE_0LD0LG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1RF_1RD0RC_0LE0RB_1LA1LE_0RD0RG_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
