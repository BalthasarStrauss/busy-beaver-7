(* CTL7D_5775.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5775) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5775_00 : ~halts (TM_from_str "1RB0LG_1RC0RF_0LD0RA_0RB0LE_1LD1LF_0RG---_1LC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC0LF_0RD0LA_0LB0RE_1RD1RF_0LG---_1RC1LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5775_01 : ~halts (TM_from_str "1RB0LG_1RC1RA_1LD1RE_1LA1LE_0LD0RF_---1RC_0RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1RD1LE_1RA1RE_0RD0LF_---1LC_0LB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5775_02 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD0RD_1LE1RA_---1RF_1LB1LF_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1LD0LD_1RE1LA_---1LF_1RB1RF_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5775_03 : ~halts (TM_from_str "1RB0LG_1RC1RA_1RD1RG_0LE1LF_0LG1LD_---0LE_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LA_1LD1LG_0RE1RF_0RG1RD_---0RE_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5775_04 : ~halts (TM_from_str "1RB0LG_1RC1RB_1LD---_1LE1RD_0RB1LF_0RG1LA_0RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1LC1LB_1RD---_1RE1LD_0LB1RF_0LG1RA_0LE0RE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5775_05 : ~halts (TM_from_str "1RB0RA_0LC0RD_0RG1RD_1LE---_1RG0LF_0LC0LE_0RE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LD_0LG1LD_1RE---_1LG0RF_0RC0RE_0LE1LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5775_06 : ~halts (TM_from_str "1RB0RA_0LC0RE_1LD1LB_0RA1LB_0RF1LF_0LB1RG_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC0LE_1RD1RB_0LA1RB_0LF1RF_0RB1LG_1LB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5775_07 : ~halts (TM_from_str "1RB0RA_0LC1RG_1RD1LD_0LE1LG_0LC1RF_1RE---_0RA0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0RC1LG_1LD1RD_0RE1RG_0RC1LF_1LE---_0LA0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5775_08 : ~halts (TM_from_str "1RB0RA_0RC0LE_1LD1RA_1LB0RC_1LF0LG_1RA1LD_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RE_1RD1LA_1RB0LC_1RF0RG_1LA1RD_1RF---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5775_09 : ~halts (TM_from_str "1RB0RA_0RC0LF_1LD0LG_1LE0LB_0RA0RB_0LD0LG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0RF_1RD0RG_1RE0RB_0LA0LB_0RD0RG_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5775_10 : ~halts (TM_from_str "1RB0RA_0RC0RD_1LD1LF_1LE1RD_1RB1LC_0LG0LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_0LC0LD_1RD1RF_1RE1LD_1LB1RC_0RG0RE_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5775_11 : ~halts (TM_from_str "1RB0RA_1LC0LB_0LD0LB_0RE0RB_0RF---_1RG1RF_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0RB_0RD0RB_0LE0LB_0LF---_1LG1LF_0LA1LE") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5775_12 : ~halts (TM_from_str "1RB0RA_1LC0RA_1LA0LD_1LE0LF_1LF0LE_1LC1RG_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LA_1RA0RD_1RE0RF_1RF0RE_1RC1LG_---0RE") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5775_13 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LA0LD_0LC1LG_1RF---_1RB0RB_1RC0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LE_1RA0RD_0RC1RG_1LF---_1LB0LB_1LC0RC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5775_14 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LA0LD_1LE0RC_1LF---_0LC0LE_0RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_1RA0RD_1RE0LC_1RF---_0RC0RE_0LA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5775_15 : ~halts (TM_from_str "1RB0RA_1LC0RG_1LA0LD_1LE1RC_1LF---_0LC0LE_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC0LG_1RA0RD_1RE1LC_1RF---_0RC0RE_0LA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5775_16 : ~halts (TM_from_str "1RB0RA_1LC1RA_1LB0LD_1LE1LF_1LA1LB_---0LG_1LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1RB0RD_1RE1RF_1RA1RB_---0RG_1RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5775_17 : ~halts (TM_from_str "1RB0RA_1LC1RA_1RD0LD_1LA1LE_---0LF_1LG0LC_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LA_1LD0RD_1RA1RE_---0RF_1RG0RC_1RA0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5775_18 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LA0LD_1LE0LD_1LF---_0LC0LE_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RA0RD_1RE0RD_1RF---_0RC0RE_1RA1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5775_19 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LA0LD_1LE0RB_1LF---_0LC0LE_1LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RA0RD_1RE0LB_1RF---_0RC0RE_1RA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5775_20 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LA0LD_1LE1RB_1LF---_0LC0LE_1LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RA0RD_1RE1LB_1RF---_0RC0RE_1RA1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5775_21 : ~halts (TM_from_str "1RB0RA_1LC1RG_1LA0LD_1LE1RC_1LF---_0LC0LE_1LB0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1RC1LG_1RA0RD_1RE1LC_1RF---_0RC0RE_1RB0RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5775_22 : ~halts (TM_from_str "1RB0RA_1RC---_0RD1RG_0LE0LD_1LF1LA_0RA1LD_1RB1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC---_0LD1LG_0RE0RD_1RF1RA_0LA1RD_1LB1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5775_23 : ~halts (TM_from_str "1RB0RA_1RC0LG_1LD1RF_---0LE_0LA1LE_0RD1RB_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0RG_1RD1LF_---0RE_0RA1RE_0LD1LB_0LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5775_24 : ~halts (TM_from_str "1RB0RA_1RC0RG_1LD1RF_1LB0LE_0RB0LD_1RC1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LA_1LC0LG_1RD1LF_1RB0RE_0LB0RD_1LC1RG_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
