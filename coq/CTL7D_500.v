(* CTL7D_500.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 500) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_500_00 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LF0LD_1RE0RB_1RB0LE_1RD0RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RF0RD_1LE0LB_1LB0RE_1LD0LF_---1RA") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_500_01 : ~halts (TM_from_str "1RB0LG_1LC1RA_0LF1LD_1RE0LC_1RG0LF_0RD1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0RF1RD_1LE0RC_1LG0RF_0LD1LA_---0LC") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_500_02 : ~halts (TM_from_str "1RB0LG_1LC1RA_0RA0LD_1RE0LC_0RF---_1RC1RA_1RD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_0LA0RD_1LE0RC_0LF---_1LC1LA_1LD0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_500_03 : ~halts (TM_from_str "1RB0LG_1LC1RA_1LD0RC_0LE---_1LF0LA_1RB0LC_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_1RD0LC_0RE---_1RF0RA_1LB0RC_1LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_500_04 : ~halts (TM_from_str "1RB0LG_1LC1RA_1LD0RC_0LE---_1LF0LA_1RB0LC_1RF1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_1RD0LC_0RE---_1RF0RA_1LB0RC_1LF1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_500_05 : ~halts (TM_from_str "1RB0LG_1LC1RA_1LF0LD_0LE1LD_1RF1LA_0LE1RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_1RF0RD_0RE1RD_1LF1RA_0RE1LC_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_500_06 : ~halts (TM_from_str "1RB0LG_1LC1RA_1RD0LC_1LE0RB_0LF0LE_0LB0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LA_1LD0RC_1RE0LB_0RF0RE_0RB0RA_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_500_07 : ~halts (TM_from_str "1RB0LG_1LC1RB_---0RD_1RF1RE_0RD1RG_1LA1LF_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_---0LD_1LF1LE_0LD1LG_1RA1RF_1RF0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_500_08 : ~halts (TM_from_str "1RB0LG_1LC1RB_0LE1RD_1LD0RB_0RC0LF_1LE0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_0RE1LD_1RD0LB_0LC0RF_1RE0RA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_500_09 : ~halts (TM_from_str "1RB0LG_1LC1RB_0LE1RD_1LE0RB_0RD0LF_1LE0LA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_0RE1LD_1RE0LB_0LD0RF_1RE0RA_---0RE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_500_10 : ~halts (TM_from_str "1RB0LG_1LC1RB_0LG1LD_0LE0LA_0LF1LD_1RG---_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_0RG1RD_0RE0RA_0RF1RD_1LG---_0LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_500_11 : ~halts (TM_from_str "1RB0LG_1LC1RB_0RD0LB_1RE1RD_1RF0RD_0LG0LA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_0LD0RB_1LE1LD_1LF0LD_0RG0RA_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_500_12 : ~halts (TM_from_str "1RB0LG_1LC1RB_0RF0LD_1LE0LA_0LB0RB_0RA1RC_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_0LF0RD_1RE0RA_0RB0LB_0LA1LC_0LB---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_500_13 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LA1LD_1LE1RF_0LF---_0RB0RD_0LF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_1RA1RD_1RE1LF_0RF---_0LB0LD_0RF0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_500_14 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LD1LD_1RE1LF_0RB1RE_0LA0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_1RD1RD_1LE1RF_0LB1LE_0RA0RC_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_500_15 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LE0RD_0RF1RC_1LA1LC_1RE0LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LB_1RE0LD_0LF1LC_1RA1RC_1LE0RC_0RE---") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_500_16 : ~halts (TM_from_str "1RB0LG_1LC1RC_0RD1RB_1LE0RG_1LF---_1LA1LA_0RE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LC_0LD1LB_1RE0LG_1RF---_1RA1RA_0LE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_500_17 : ~halts (TM_from_str "1RB0LG_1LC1RC_0RF0LD_0LE1LB_1RC0LA_0RB1RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LC_0LF0RD_0RE1RB_1LC0RA_0LB1LA_---1LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_500_18 : ~halts (TM_from_str "1RB0LG_1LC1RD_0LE0LD_0RB1LF_1RA0LA_0LA0RB_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_0RE0RD_0LB1RF_1LA0RA_0RA0LB_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_500_19 : ~halts (TM_from_str "1RB0LG_1LC1RD_0RA1LA_0LF1RE_1LF0LE_---0RG_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_0LA1RA_0RF1LE_1RF0RE_---0LG_1LC1RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_500_20 : ~halts (TM_from_str "1RB0LG_1LC1RD_0RB0LD_0RE1LF_1LB1RE_---1LA_1LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_0LB0RD_0LE1RF_1RB1LE_---1RA_1RC1RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_500_21 : ~halts (TM_from_str "1RB0LG_1LC1RD_1LA0LC_0RE0LB_0RF1RE_1LB1LA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1RA0RC_0LE0RB_0LF1LE_1RB1RA_---1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_500_22 : ~halts (TM_from_str "1RB0LG_1LC1RD_1LD1LA_0RF1LE_1LA0LB_0RC1RE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1RD1RA_0LF1RE_1RA0RB_0LC1LE_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_500_23 : ~halts (TM_from_str "1RB0LG_1LC1RD_1LD1LA_0RF1LE_1LA0LB_0RC1RE_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1RD1RA_0LF1RE_1RA0RB_0LC1LE_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_500_24 : ~halts (TM_from_str "1RB0LG_1LC1RD_1LE1LA_0RB0RE_1LF0LC_1RB---_1LC0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RG_1RC1LD_1RE1RA_0LB0LE_1RF0RC_1LB---_1RC0RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
