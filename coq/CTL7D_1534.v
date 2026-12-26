(* CTL7D_1534.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1534) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1534_00 : ~halts (TM_from_str "1RB1LC_1LC1RF_1RE0LD_1LC0LC_1RA0RC_1RG---_0LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LF_1LE0RD_1RC0RC_1LA0LC_1LG---_0RE0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1534_01 : ~halts (TM_from_str "1RB1LC_1RC0LA_1LD0LG_1LE1LA_0RF---_1LF0RG_0LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RA_1RD0RG_1RE1RA_0LF---_1RF0LG_0RA1LF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1534_02 : ~halts (TM_from_str "1RB1LC_1RC0LF_1LA1LD_1RE0LB_0LC1RB_0LG0RD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RF_1RA1RD_1LE0RB_0RC1LB_0RG0LD_---1LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1534_03 : ~halts (TM_from_str "1RB1LC_1RC0LG_1RD0RA_1RE0RC_0LF---_1LB1RF_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0RG_1LD0LA_1LE0LC_0RF---_1RB1LF_1RF1RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1534_04 : ~halts (TM_from_str "1RB1LC_1RC0RD_1LA0LD_1LC1LE_1LF0RC_---0RG_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LD_1RA0RD_1RC1RE_1RF0LC_---0LG_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1534_05 : ~halts (TM_from_str "1RB1LC_1RC0RG_1LD0RE_---1LE_0LA1RF_0LD0RA_1RG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC0LG_1RD0LE_---1RE_0RA1LF_0RD0LA_1LG0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1534_06 : ~halts (TM_from_str "1RB1LC_1RC1RF_1RD1LE_1LE0RA_1LC1LF_0RG0LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1LC1LF_1LD1RE_1RE0LA_1RC1RF_0LG0RC_---0RB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1534_07 : ~halts (TM_from_str "1RB1LD_0LB1LC_1RA1LC_1LA1RE_0RD1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RB1RC_1LA1RC_1RA1LE_0LD1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1534_08 : ~halts (TM_from_str "1RB1LD_0LB1RC_1LA1RA_1LE0LG_0LF0LE_1RF0RB_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RB1LC_1RA1LA_1RE0RG_0RF0RE_1LF0LB_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1534_09 : ~halts (TM_from_str "1RB1LD_0LC---_1LA1RC_1RE0LF_0RD1LC_0LD1LG_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC---_1RA1LC_1LE0RF_0LD1RC_0RD1RG_1RE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1534_10 : ~halts (TM_from_str "1RB1LD_0LC0RA_1LA1LC_1RB1LE_1RF0LF_0LG0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LA_1RA1RC_1LB1RE_1LF0RF_0RG0RC_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1534_11 : ~halts (TM_from_str "1RB1LD_0LC0RC_1LA1RC_0LE1LF_0RB---_0LG0LA_1LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LC_1RA1LC_0RE1RF_0LB---_0RG0RA_1RA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1534_12 : ~halts (TM_from_str "1RB1LD_0LC0RC_1LA1RC_0LE1LF_0RB0LE_0LG0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LC_1RA1LC_0RE1RF_0LB0RE_0RG0RA_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1534_13 : ~halts (TM_from_str "1RB1LD_0LC0RF_0LD1LB_1RE1LD_1LA0LE_1RA0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC0LF_0RD1RB_1LE1RD_1RA0RE_1LA0LG_0LA---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1534_14 : ~halts (TM_from_str "1RB1LD_0RC---_1LD0RE_1LE0LF_0LA1LE_0LG0RG_0RD1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1RD0LE_1RE0RF_0RA1RE_0RG0LG_0LD1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1534_15 : ~halts (TM_from_str "1RB1LD_0RC---_1RD0LG_0LE0RG_0LA1LF_1LD0LB_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC---_1LD0RG_0RE0LG_0RA1RF_1RD0RB_0RF0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1534_16 : ~halts (TM_from_str "1RB1LD_0RC0LB_0LD1RE_1LB1LD_0RF---_0RA1RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RB_0RD1LE_1RB1RD_0LF---_0LA1LG_1LA1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1534_17 : ~halts (TM_from_str "1RB1LD_0RC0LG_0RD0RG_1LD0LE_0LA1RF_1RB---_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RG_0LD0LG_1RD0RE_0RA1LF_1LB---_1LE0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1534_18 : ~halts (TM_from_str "1RB1LD_0RC1RG_1RD0LA_1RE1LF_1LA0RB_0LA1LD_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LG_1LD0RA_1LE1RF_1RA0LB_0RA1RD_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1534_19 : ~halts (TM_from_str "1RB1LD_1LB0RC_1RD1LC_0RF1LE_---0LC_---1RG_0RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RB0LC_1LD1RC_0LF1RE_---0RC_---1LG_0LB1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1534_20 : ~halts (TM_from_str "1RB1LD_1LC0LB_1RC1LA_1RE0LG_---0RF_1LA1RF_1LE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0RB_1LC1RA_1LE0RG_---0LF_1RA1LF_1RE1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1534_21 : ~halts (TM_from_str "1RB1LD_1LC0RA_1RD1LB_0LC1RE_0RG1RF_0RD1LD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_1LD1RB_0RC1LE_0LG1LF_0LD1RD_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1534_22 : ~halts (TM_from_str "1RB1LD_1LC0RA_1RE0LD_0LC0RA_0RF---_1RG1RC_0RF1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LA_1LE0RD_0RC0LA_0LF---_1LG1LC_0LF1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1534_23 : ~halts (TM_from_str "1RB1LD_1LC0RC_1LA1RA_0LE1LA_1RF0LF_1RB1LG_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LC_1RA1LA_0RE1RA_1LF0RF_1LB1RG_---0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1534_24 : ~halts (TM_from_str "1RB1LD_1LC0RD_0LG1LA_1RF0LE_0LB---_0RB0RG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LD_0RG1RA_1LF0RE_0RB---_0LB0LG_1LA1RE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
