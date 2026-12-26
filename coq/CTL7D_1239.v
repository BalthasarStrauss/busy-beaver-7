(* CTL7D_1239.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1239) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1239_00 : ~halts (TM_from_str "1RB1LF_1LC1RG_0LE1RD_0RB1RC_1LF0RB_0LA1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_0RE1LD_0LB1LC_1RF0LB_0RA1RF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1239_01 : ~halts (TM_from_str "1RB1LF_1LC1RG_0LE1RD_0RG1RC_1RF0RB_0LA1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_0RE1LD_0LG1LC_1LF0LB_0RA1RF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1239_02 : ~halts (TM_from_str "1RB1LF_1LC1RG_0LE1RD_1LG1RC_1RF0RB_0LA1LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_0RE1LD_1RG1LC_1LF0LB_0RA1RF_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1239_03 : ~halts (TM_from_str "1RB1LF_1LC1RG_0RA0LD_1LE0RD_0LB0RC_1RE0RD_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_0LA0RD_1RE0LD_0RB0LC_1LE0LD_0LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1239_04 : ~halts (TM_from_str "1RB1LF_1LC1RG_0RD1RC_0LE0LD_1LA1LD_1RB0LF_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_0LD1LC_0RE0RD_1RA1RD_1LB0RF_0LF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1239_05 : ~halts (TM_from_str "1RB1LF_1LC1RG_1LA1LD_0RE0LA_---1RA_1RB0LG_1RD1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_1RA1RD_0LE0RA_---1LA_1LB0RG_1LD1LC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1239_06 : ~halts (TM_from_str "1RB1LF_1LC1RG_1LF0LD_1LE---_1LB0RF_0LG0LC_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_1RF0RD_1RE---_1RB0LF_0RG0RC_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1239_07 : ~halts (TM_from_str "1RB1LF_1LC1RG_1LF0LD_1LE---_1LB1LF_0LG0LC_0RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_1RF0RD_1RE---_1RB1RF_0RG0RC_0LA0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1239_08 : ~halts (TM_from_str "1RB1LF_1LC1RG_1RA0LD_0RE0RE_1LB1RA_---0LG_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_1LA0RD_0LE0LE_1RB1LA_---0RG_1LD0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1239_09 : ~halts (TM_from_str "1RB1LF_1LC1RG_1RD0LB_0RF0RE_1RD---_1LG0LC_1LA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_1LD0RB_0LF0LE_1LD---_1RG0RC_1RA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1239_10 : ~halts (TM_from_str "1RB1LF_1LC1RG_1RD0LC_0RE0RA_0RF1RC_1LB1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_1LD0RC_0LE0LA_0LF1LC_1RB1LF_---1RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1239_11 : ~halts (TM_from_str "1RB1LF_1LC1RG_1RE0LD_0LB---_0RG1LA_0RE1LE_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_1LE0RD_0RB---_0LG1RA_0LE1RE_1RA0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1239_12 : ~halts (TM_from_str "1RB1LF_1LC1RG_1RE0LD_0LB---_0RG1LA_1RB1LE_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_1LE0RD_0RB---_0LG1RA_1LB1RE_1RA0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1239_13 : ~halts (TM_from_str "1RB1LF_1LC1RG_1RE0LD_1LC0LC_1RA0RF_1RE0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LG_1LE0RD_1RC0RC_1LA0LF_1LE0LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1239_14 : ~halts (TM_from_str "1RB1LF_1RC---_0LD0LG_1LA0RE_1RD1LE_1LC0LG_1LE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_0RD0RG_1RA0LE_1LD1RE_1RC0RG_1RE0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1239_15 : ~halts (TM_from_str "1RB1LF_1RC---_0RD0RF_1LE1RC_1LF0LA_0RG0LE_1RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_0LD0LF_1RE1LC_1RF0RA_0LG0RE_1LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1239_16 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1LE_1RE0RG_1LF1LE_1LC0LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_0LD1RE_1LE0LG_1RF1RE_1RC0RF_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1239_17 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1RB_1RE0LG_1RF0RE_1LD0LA_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_0LD1LB_1LE0RG_1LF0LE_1RD0RA_0RA0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1239_18 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1RC_1RE1RA_1LD1RG_0LA0LF_1LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_0LD1LC_1LE1LA_1RD1LG_0RA0RF_1RE0LG") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1239_19 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1RD_1LE0LA_0RA0RE_0LG1LC_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_0LD1LD_1RE0RA_0LA0LE_0RG1RC_0RA1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1239_20 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1RE_1RE0RG_1LF1LE_1LC0LF_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_0LD1LE_1LE0LG_1RF1RE_1RC0RF_0LA1LG") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1239_21 : ~halts (TM_from_str "1RB1LF_1RC---_0RD1RG_1LE1RC_0LA0LD_0LE1LF_1RE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_0LD1LG_1RE1LC_0RA0RD_0RE1RF_1LE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1239_22 : ~halts (TM_from_str "1RB1LF_1RC---_1LD0LE_1RG0LC_0LF0RA_0LC1LE_1RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1RD0RE_1LG0RC_0RF0LA_0RC1RE_1LD1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1239_23 : ~halts (TM_from_str "1RB1LF_1RC---_1LD0RE_0LF0LC_1LC1RF_1RG0LA_1RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1RD0LE_0RF0RC_1RC1LF_1LG0RA_1LA1LE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1239_24 : ~halts (TM_from_str "1RB1LF_1RC---_1LD0RF_1LE1LD_0LA0LD_1RG0RE_0RA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC---_1RD0LF_1RE1RD_0RA0RD_1LG0LE_0LA1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
