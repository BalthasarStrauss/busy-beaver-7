(* CTL7D_4390.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 4390) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4390_00 : ~halts (TM_from_str "1RB0LF_0RC---_0RD1LC_1LE1LG_1RA0RG_1LG1LF_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC---_0LD1RC_1RE1RG_1LA0LG_1RG1RF_1LE0RA") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4390_01 : ~halts (TM_from_str "1RB0LF_0RC0LC_0LD1LE_1LB0LG_0RA1LA_1RE---_1RB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0RC_0RD1RE_1RB0RG_0LA1RA_1LE---_1LB1RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4390_02 : ~halts (TM_from_str "1RB0LF_0RC0RB_1LD0LG_0LE---_1LF0RC_0RA1LC_1LG1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LB_1RD0RG_0RE---_1RF0LC_0LA1RC_1RG1RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4390_03 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA0LA_1RE0RA_1LA1RG_1LC1LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA0RA_1LE0LA_1RA1LG_1RC1RF_---0LB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4390_04 : ~halts (TM_from_str "1RB0LF_0RC0RD_1LA1LG_1LE0RA_0LE0LA_1LC1LF_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC0LD_1RA1RG_1RE0LA_0RE0RA_1RC1RF_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4390_05 : ~halts (TM_from_str "1RB0LF_1LC0RC_1RE1LD_1RE0LG_---1RA_0RB1LF_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LC_1LE1RD_1LE0RG_---1LA_0LB1RF_0RB1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4390_06 : ~halts (TM_from_str "1RB0LF_1LC0RE_---1LD_1LA1RD_0RC0RA_1LD1LG_1LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LE_---1RD_1RA1LD_0LC0LA_1RD1RG_1RF0LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4390_07 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RB_0LG1RE_---1RF_1LA1RD_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LB_0RG1LE_---1LF_1RA1LD_1RF1RG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4390_08 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RE_1LA0LE_1RG1LF_1LA1LC_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LE_1RA0RE_1LG1RF_1RA1RC_0LD---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4390_09 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD---_0LE0RG_0LF1LE_1LA0LA_1RB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD---_0RE0LG_0RF1RE_1RA0RA_1LB0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4390_10 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD0RD_0RE1LB_1LD1LF_1LA1LG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD0LD_0LE1RB_1RD1RF_1RA1RG_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4390_11 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD1LE_0RE0RF_1LF1RG_1LA1LC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD1RE_0LE0LF_1RF1LG_1RA1RC_---1RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4390_12 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD1LG_0RE0RF_1LF---_1LA1LC_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD1RG_0LE0LF_1RF---_1RA1RC_1RF1RG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4390_13 : ~halts (TM_from_str "1RB0LF_1RC0RA_1RD1LG_0RE0RF_1LF---_1LA1LC_1LF1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LA_1LD1RG_0LE0LF_1RF---_1RA1RC_1RF1LF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4390_14 : ~halts (TM_from_str "1RB0LF_1RC0RG_0LD0RA_1LE1LD_0LA0RE_1LA0LC_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_0RD0LA_1RE1RD_0RA0LE_1RA0RC_0RD---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4390_15 : ~halts (TM_from_str "1RB0LF_1RC0RG_1RD0RB_1LE---_0LF1LE_1LB0RG_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0LG_1LD0LB_1RE---_0RF1RE_1RB0LG_0RD1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4390_16 : ~halts (TM_from_str "1RB0LF_1RC1LF_1RD0RG_1RE0LF_1LF---_0LA0LB_0RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RF_1LD0LG_1LE0RF_1RF---_0RA0RB_0LB0RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4390_17 : ~halts (TM_from_str "1RB0LF_1RC1LF_1RD0RG_1RE0LF_1LF---_0LA0LB_0RB1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1RF_1LD0LG_1LE0RF_1RF---_0RA0RB_0LB1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4390_18 : ~halts (TM_from_str "1RB0LF_1RC1RE_1RD0RG_0RE---_1LA0LC_1LE1LF_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1LD0LG_0LE---_1RA0RC_1RE1RF_0LA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4390_19 : ~halts (TM_from_str "1RB0LF_1RC1RE_1RD0RG_0RE---_1LA0LC_1LE1LF_0RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1LD0LG_0LE---_1RA0RC_1RE1RF_0LA0LG") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4390_20 : ~halts (TM_from_str "1RB0LF_1RC1RE_1RD0RG_0RE---_1LA0LC_1LE1LF_0RA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC1LE_1LD0LG_0LE---_1RA0RC_1RE1RF_0LA1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4390_21 : ~halts (TM_from_str "1RB0LG_0LC0LB_1LE0RD_1RC1RF_1RF1LA_1LB0RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0RB_1RE0LD_1LC1LF_1LF1RA_1RB0LC_---1RC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4390_22 : ~halts (TM_from_str "1RB0LG_0LC0RF_0RD1LB_1RE1LG_1RA0RE_---0LB_1LC1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0RC0LF_0LD1RB_1LE1RG_1LA0LE_---0RB_1RC1RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_4390_23 : ~halts (TM_from_str "1RB0LG_0RC0RD_1LA0LA_0RE0RA_1LE1RF_---0LC_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LD_1RA0RA_0LE0LA_1RE1LF_---0RC_1RC1RG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_4390_24 : ~halts (TM_from_str "1RB0LG_0RC0RE_0RD0RB_1RE---_1RF1RA_1LA0LE_1LE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_0LC0LE_0LD0LB_1LE---_1LF1LA_1RA0RE_1RE1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
