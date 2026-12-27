(* CTL7D_2434.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2434) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2434_00 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD0RD_0LE---_1RA1LA_1LE1RG_1RE1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD0LD_0RE---_1LA1RA_1RE1LG_1LE1LB") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2434_01 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD1RE_0LA1LD_1RF1LG_1LD1RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD1LE_0RA1RD_1LF1RG_1RD1LA_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2434_02 : ~halts (TM_from_str "1RB0LE_0RC1RF_1RD1RE_1LA0RD_1LC1LF_0LG0RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LF_1LD1LE_1RA0LD_1RC1RF_0RG0LA_---1RE") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2434_03 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD---_1LE1RD_1LA0LF_0LA0RD_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD---_1RE1LD_1RA0RF_0RA0LD_0LB1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2434_04 : ~halts (TM_from_str "1RB0LE_0RC1RG_1RD0LF_1LE0RB_0LF1LD_0LA0RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC1LG_1LD0RF_1RE0LB_0RF1RD_0RA0LD_---0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2434_05 : ~halts (TM_from_str "1RB0LE_1LC---_1LD1RD_1RF0RE_1RF0LF_0RG1LA_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_1RD1LD_1LF0LE_1LF0RF_0LG1RA_1RC0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2434_06 : ~halts (TM_from_str "1RB0LE_1LC0RA_1RD1RC_1LA0RF_1LA0LA_0RG---_1LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LA_1LD1LC_1RA0LF_1RA0RA_0LG---_1RF0RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2434_07 : ~halts (TM_from_str "1RB0LE_1LC0RE_1LD0LB_0RA0LC_1RF---_0RD0RG_1RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LE_1RD0RB_0LA0RC_1LF---_0LD0LG_1LD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2434_08 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RG1LD_1RA0LF_---0RF_1RC0LD_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_0LG1RD_1LA0RF_---0LF_1LC0RD_0LA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2434_09 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD0LB_0RA1RA_1RD0LG_1LB0RD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD0RB_0LA1LA_1LD0RG_1RB0LD_0LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2434_10 : ~halts (TM_from_str "1RB0LE_1LC0RF_1LD1LB_0LE1LG_1RF---_0RA0LB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LF_1RD1RB_0RE1RG_1LF---_0LA0RB_0RB---") (RWL_mod_FAR 40000 20000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2434_11 : ~halts (TM_from_str "1RB0LE_1LC1LC_1LD0LB_1RE0LC_1RA1RF_0RD0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1RC_1RD0RB_1LE0RC_1LA1LF_0LD0LG_1RE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2434_12 : ~halts (TM_from_str "1RB0LE_1LC1RF_1RE0LD_1LC1RB_1LA1LE_1RB1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LF_1LE0RD_1RC1LB_1RA1RE_1LB1LG_---0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2434_13 : ~halts (TM_from_str "1RB0LE_1LC1RG_1LD0LD_0LE0LC_1RE0RF_1LG---_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC1LG_1RD0RD_0RE0RC_1LE0LF_1RG---_0LB1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2434_14 : ~halts (TM_from_str "1RB0LE_1RC---_1LD1RD_0RA1LA_0RF1LG_0LA0LF_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_1RD1LD_0LA1RA_0LF1RG_0RA0RF_1RE0LC") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2434_15 : ~halts (TM_from_str "1RB0LE_1RC0LB_0LD0RA_---1LE_1RG1LF_1RB1LG_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RB_0RD0LA_---1RE_1LG1RF_1LB1RG_0LB1RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2434_16 : ~halts (TM_from_str "1RB0LE_1RC0LC_1RD1RC_1LA0RF_1LC0LA_1RB0RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RC_1LD1LC_1RA0LF_1RC0RA_1LB0LG_1RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2434_17 : ~halts (TM_from_str "1RB0LE_1RC0LD_1RD1RC_1LA1RF_1LA0LA_0RG---_1LG1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RD_1LD1LC_1RA1LF_1RA0RA_0LG---_1RG1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2434_18 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD0LF_1LE1RF_1LA0LD_0LF0RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD0RF_1RE1LF_1RA0RD_0RF0LG_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2434_19 : ~halts (TM_from_str "1RB0LE_1RC0RA_0RD1RE_0LE---_1LA0RF_1LG0RG_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LA_0LD1LE_0RE---_1RA0LF_1RG0LG_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2434_20 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RA_1LA0LD_1LD1LF_1LG---_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LB_1RD0LA_1RA0RD_1RD1RF_1RG---_0RE1LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2434_21 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD1RF_1RE0RA_1LA0LE_0LF0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LC_1LD1LF_1LE0LA_1RA0RE_0RF0LG_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2434_22 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD0LD_0RA1LA_1LB1LF_0RB1LG_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD0RD_0LA1RA_1RB1RF_0LB1RG_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2434_23 : ~halts (TM_from_str "1RB0LE_1RC0RD_1LD0LD_0RA1LA_1LB1LF_0RB1LG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LD_1RD0RD_0LA1RA_1RB1RF_0LB1RG_---0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2434_24 : ~halts (TM_from_str "1RB0LE_1RC0RF_1RD0LF_1LA0RE_1LA0LA_1RB1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LF_1LD0RF_1RA0LE_1RA0RA_1LB1LG_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
