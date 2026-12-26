(* CTL7D_1866.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1866) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1866_00 : ~halts (TM_from_str "1RB0LC_1LC0RD_0LE0LD_0RB1LA_0RF0LF_1LG0RA_1LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_0RE0RD_0LB1RA_0LF0RF_1RG0LA_1RA---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1866_01 : ~halts (TM_from_str "1RB0LC_1LC0RD_1LD0RA_0LE1LD_1RF0LF_0RB1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1RD0LA_0RE1RD_1LF0RF_0LB1RG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1866_02 : ~halts (TM_from_str "1RB0LC_1LC0RD_1RD0LB_0RA1LE_0LF0LF_1LG0RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LD_1LD0RB_0LA1RE_0RF0RF_1RG0LE_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1866_03 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LF0LD_1LA0LA_0RB0LA_1RG---_0LD1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LE_1RF0RD_1RA0RA_0LB0RA_1LG---_0RD1RG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1866_04 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RE0LD_1LE0LA_1RB1RA_1RG---_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0LE0RD_1RE0RA_1LB1LA_1LG---_1RA1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1866_05 : ~halts (TM_from_str "1RB0LC_1LC0RF_0RG0LD_1RD0RE_1LA0LG_1LE0RA_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LF_0LG0RD_1LD0LE_1RA0RG_1RE0LA_0RF---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1866_06 : ~halts (TM_from_str "1RB0LC_1LC0RG_1RF0RD_1RC0LE_1LD0LD_1RA1RF_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0LG_1LF0LD_1LC0RE_1RD0RD_1LA1LF_1LE---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1866_07 : ~halts (TM_from_str "1RB0LC_1LC1LB_---0RD_1RF1LE_0LD1LB_1RA0RG_0LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1RB_---0LD_1LF1RE_0RD1RB_1LA0LG_0RB0RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1866_08 : ~halts (TM_from_str "1RB0LC_1LC1RA_1RD1LB_0RG0RE_---1LF_0RA1LE_1RD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LA_1LD1RB_0LG0LE_---1RF_0LA1RE_1LD1LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1866_09 : ~halts (TM_from_str "1RB0LC_1LC1RB_1RF1LD_1LA1LE_---0LC_1LG0RB_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_1LF1RD_1RA1RE_---0RC_1RG0LB_1RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1866_10 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LA0LD_0RE1LC_0RA---_1RG1RE_1RB1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1RA0RD_0LE1RC_0LA---_1LG1LE_1LB1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1866_11 : ~halts (TM_from_str "1RB0LC_1LC1RF_1LD0RC_0LE0RE_1RF0LF_0RB1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LF_1RD0LC_0RE0LE_1LF0RF_0LB1RG_---1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1866_12 : ~halts (TM_from_str "1RB0LC_1RC---_1LD1RG_1LE0LE_1RF0LD_0RA0RD_1RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC---_1RD1LG_1RE0RE_1LF0RD_0LA0LD_1LA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1866_13 : ~halts (TM_from_str "1RB0LC_1RC0LF_1RD1RG_1LE1LG_---1LF_0LA0RA_0LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0RF_1LD1LG_1RE1RG_---1RF_0RA0LA_0RD0RB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1866_14 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1RE_---1LC_0RB0LF_0LG0LF_1RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD1LE_---1RC_0LB0RF_0RG0RF_1LG0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1866_15 : ~halts (TM_from_str "1RB0LC_1RC0RA_1RD0LE_1LA0RF_0RD1LC_1RD1RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LA_1LD0RE_1RA0LF_0LD1RC_1LD1LG_---0RA") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1866_16 : ~halts (TM_from_str "1RB0LC_1RC0RD_0RD1LD_1LE1RB_1LA0LF_1LG0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LD_0LD1RD_1RE1LB_1RA0RF_1RG0RE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1866_17 : ~halts (TM_from_str "1RB0LC_1RC0RD_1LA0LD_1LE0RF_1LF0LG_1LA1RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LD_1RA0RD_1RE0LF_1RF0RG_1RA1LD_1RC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1866_18 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD0LE_0LA1LD_0LA0RF_1RG---_0RA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_0RD0RE_0RA1RD_0RA0LF_1LG---_0LA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1866_19 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD1LD_1LA1LD_0RG1RF_1LC0RA_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_0RD1RD_1RA1RD_0LG1LF_1RC0LA_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1866_20 : ~halts (TM_from_str "1RB0LC_1RC0RE_0RD1LF_1LE1RD_1LB0LC_1LG0LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_0LD1RF_1RE1LD_1RB0RC_1RG0RB_---1RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1866_21 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LA1LD_1LA0LF_1RD1LE_1LG1RA_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_1RA1RD_1RA0RF_1LD1RE_1RG1LA_---0RA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1866_22 : ~halts (TM_from_str "1RB0LC_1RC0RF_1LD1RA_1RE0LD_0LE1LA_0RC1RG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LF_1RD1LA_1LE0RD_0RE1RA_0LC1LG_0LB---") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1866_23 : ~halts (TM_from_str "1RB0LC_1RC1LF_1RD0LA_1RE0RA_1LF0RG_1RA0LB_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1RF_1LD0RA_1LE0LA_1RF0LG_1LA0RB_1LD---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1866_24 : ~halts (TM_from_str "1RB0LC_1RC1RE_1LA0LD_1LC1LA_0RG1RF_1RB---_0LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC1LE_1RA0RD_1RC1RA_0LG1LF_1LB---_0RG0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
