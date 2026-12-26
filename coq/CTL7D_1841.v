(* CTL7D_1841.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1841) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1841_00 : ~halts (TM_from_str "1RB1RF_1LC0LE_0RA0LD_1LA1LA_0RG1LB_1LC1RG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_0LA0RD_1RA1RA_0LG1RB_1RC1LG_0LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1841_01 : ~halts (TM_from_str "1RB1RF_1LC0LE_0RA0LD_1RA0LG_1RC1LB_1RA0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_0LA0RD_1LA0RG_1LC1RB_1LA0LA_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1841_02 : ~halts (TM_from_str "1RB1RF_1LC0LE_1LD0LB_0RE1LB_1RC0RA_1RG0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_1RD0RB_0LE1RB_1LC0LA_1LG0LA_---0LC") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1841_03 : ~halts (TM_from_str "1RB1RF_1LC0LE_1LD0LC_0RE0RF_1RA1RD_0LE0LG_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_1RD0RC_0LE0LF_1LA1LD_0RE0RG_0RA---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1841_04 : ~halts (TM_from_str "1RB1RF_1LC0LE_1LF1LD_1RE0LC_---1RA_1RG1RE_1LB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_1RF1RD_1LE0RC_---1LA_1LG1LE_1RB0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1841_05 : ~halts (TM_from_str "1RB1RF_1LC0LE_1LF1LD_1RE0LC_---1RA_1RG1RE_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_1RF1RD_1LE0RC_---1LA_1LG1LE_1LB0LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1841_06 : ~halts (TM_from_str "1RB1RF_1LC0LE_1RA0LD_1LA0LB_0LD0LF_0RC1RG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_1LA0RD_1RA0RB_0RD0RF_0LC1LG_1RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1841_07 : ~halts (TM_from_str "1RB1RF_1LC0LE_1RD0LB_1RA0RC_1LB1LB_0RG---_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_1LD0RB_1LA0LC_1RB1RB_0LG---_1LA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1841_08 : ~halts (TM_from_str "1RB1RF_1LC0LE_1RD0LB_1RB0RB_1RF0LC_1RG---_0RA1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_1LD0RB_1LB0LB_1LF0RC_1LG---_0LA1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1841_09 : ~halts (TM_from_str "1RB1RF_1LC0LE_1RE0LD_1LB---_1LF0RF_1LB0RG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_1LE0RD_1RB---_1RF0LF_1RB0LG_1LF0LA") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1841_10 : ~halts (TM_from_str "1RB1RF_1LC0LE_1RE0LD_1LB0LG_1RE0RA_1LC---_1RG0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RE_1LE0RD_1RB0RG_1LE0LA_1RC---_1LG0RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1841_11 : ~halts (TM_from_str "1RB1RF_1LC0LF_0RA0LD_1LE---_0LC0LB_0RG1LC_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RF_0LA0RD_1RE---_0RC0RB_0LG1RC_0LC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1841_12 : ~halts (TM_from_str "1RB1RF_1LC0LF_0RA0LD_1LE---_0LC1LA_0RG1LC_0RC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RF_0LA0RD_1RE---_0RC1RA_0LG1RC_0LC1LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1841_13 : ~halts (TM_from_str "1RB1RF_1LC0LF_0RA0LD_1LE1LB_1LF---_0RD0RG_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RF_0LA0RD_1RE1RB_1RF---_0LD0LG_1LA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1841_14 : ~halts (TM_from_str "1RB1RF_1LC0LF_0RA0RD_1RE1LD_---0LB_1RG1LF_1LE0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RF_0LA0LD_1LE1RD_---0RB_1LG1RF_1RE0LC") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1841_15 : ~halts (TM_from_str "1RB1RF_1LC0LF_1LA0RD_---0LE_0RF1RG_1RC1LG_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RF_1RA0LD_---0RE_0LF1LG_1LC1RG_0LE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1841_16 : ~halts (TM_from_str "1RB1RF_1LC0LF_1LD0LC_0LE0LB_1RA0RD_1RE0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RF_1RD0RC_0RE0RB_1LA0LD_1LE0LG_1LF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1841_17 : ~halts (TM_from_str "1RB1RF_1LC0LF_1LD0LC_1RE0RE_0RA0LB_1RD1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RF_1RD0RC_1LE0LE_0LA0RB_1LD1LG_1LF---") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1841_18 : ~halts (TM_from_str "1RB1RF_1LC0LF_1LE0LD_1LC1LC_1RA0LC_0RE1RG_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RF_1RE0RD_1RC1RC_1LA0RC_0LE1LG_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1841_19 : ~halts (TM_from_str "1RB1RF_1LC0LF_1LE1LD_0LC1RG_0RA1LC_1RG0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RF_1RE1RD_0RC1LG_0LA1RC_1LG0LA_---0LC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1841_20 : ~halts (TM_from_str "1RB1RF_1LC0LF_1LE1RD_1RC0RD_1LD1LA_---1LG_1LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RF_1RE1LD_1LC0LD_1RD1RA_---1RG_1RB0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 2 12)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1841_21 : ~halts (TM_from_str "1RB1RF_1LC0LF_1RD0LD_0LE0RC_1RF1LD_0RA0RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RF_1LD0RD_0RE0LC_1LF1RD_0LA0LG_0LB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1841_22 : ~halts (TM_from_str "1RB1RF_1LC0LG_0LC1RD_0RE1LE_---1RA_1LB1RC_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RG_0RC1LD_0LE1RE_---1LA_1RB1LC_0RA1RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1841_23 : ~halts (TM_from_str "1RB1RF_1LC0LG_0LD0RD_1LA1RE_1LF---_0RA0LB_1RC0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RG_0RD0LD_1RA1LE_1RF---_0LA0RB_1LC0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1841_24 : ~halts (TM_from_str "1RB1RF_1LC0LG_0LD0RD_1LF1RE_1LF---_0RA0LB_1RD0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC0RG_0RD0LD_1RF1LE_1RF---_0LA0RB_1LD0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
