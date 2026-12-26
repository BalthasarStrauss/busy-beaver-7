(* CTL7D_1731.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1731) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1731_00 : ~halts (TM_from_str "1RB1RE_1LB1LC_1RD0RG_1LF0RA_1RC---_1LG0LG_1RC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1RC_1LD0LG_1RF0LA_1LC---_1RG0RG_1LC0RF") (CPS_LRU_FAR 20000 10000 4 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1731_01 : ~halts (TM_from_str "1RB1RE_1LB1RC_1RA1LD_1LC0LC_1LC1RF_1RG0RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RB1LC_1LA1RD_1RC0RC_1RC1LF_1LG0LB_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1731_02 : ~halts (TM_from_str "1RB1RE_1LC---_1LD0LC_1LE0LA_0RF0RG_1RC1LG_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1RD0RC_1RE0RA_0LF0LG_1LC1RG_1LF0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1731_03 : ~halts (TM_from_str "1RB1RE_1LC---_1RD0LC_0RA1RD_1LF0RA_1LC1LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1LD0RC_0LA1LD_1RF0LA_1RC1RG_0RF1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1731_04 : ~halts (TM_from_str "1RB1RE_1LC---_1RE1LD_0LC0LG_0RA0RF_0LA0LC_0RF0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC---_1LE1RD_0RC0RG_0LA0LF_0RA0RC_0LF0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1731_05 : ~halts (TM_from_str "1RB1RE_1LC0LA_0LD0LC_1RD1LB_0RF---_1RG1RA_0LF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RA_0RD0RC_1LD1RB_0LF---_1LG1LA_0RF1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1731_06 : ~halts (TM_from_str "1RB1RE_1LC0LD_1RA0RD_1LB1LD_---1RF_0LG0RG_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RD_1LA0LD_1RB1RD_---1LF_0RG0LG_1RG0LC") (RWL_mod_FAR 40000 20000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1731_07 : ~halts (TM_from_str "1RB1RE_1LC0LF_1LD1LC_1RA0LB_1RG1RD_1LF0RD_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0RF_1RD1RC_1LA0RB_1LG1LD_1RF0LD_---0LE") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1731_08 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LE1LD_1LE1RF_1RB0RF_0RG0LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RE1RD_1RE1LF_1LB0LF_0LG0RF_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1731_09 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LF0LD_1LA0LG_0RB0LE_0LD1RE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RF0RD_1RA0RG_0LB0RE_0RD1LE_0LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1731_10 : ~halts (TM_from_str "1RB1RE_1LC0RA_1LG0LD_1LE1RB_1RA1LF_0LD0LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LA_1RG0RD_1RE1LB_1LA1RF_0RD0RB_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1731_11 : ~halts (TM_from_str "1RB1RE_1LC0RB_1RA0LD_0LB0LF_1RA0RG_1RB1LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_1LA0RD_0RB0RF_1LA0LG_1LB1RD_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1731_12 : ~halts (TM_from_str "1RB1RE_1LC0RB_1RA0LD_1RC0LF_1RA0RG_1RB1LD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LB_1LA0RD_1LC0RF_1LA0LG_1LB1RD_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1731_13 : ~halts (TM_from_str "1RB1RE_1LC0RC_1RA0LD_1LC0LG_0LE1RF_0RC---_1LD1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LC_1LA0RD_1RC0RG_0RE1LF_0LC---_1RD1RD") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1731_14 : ~halts (TM_from_str "1RB1RE_1LC0RD_0RA0LD_1LB0LD_1RG1RF_0RC---_0LC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_0LA0RD_1RB0RD_1LG1LF_0LC---_0RC1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1731_15 : ~halts (TM_from_str "1RB1RE_1LC0RD_1RE1LD_0LC0RF_0RA1LD_1RG0LD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_1LE1RD_0RC0LF_0LA1RD_1LG0RD_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1731_16 : ~halts (TM_from_str "1RB1RE_1LC0RD_1RE1LD_0LC0RF_0RA1LD_1RG0LD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LD_1LE1RD_0RC0LF_0LA1RD_1LG0RD_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1731_17 : ~halts (TM_from_str "1RB1RE_1LC0RE_0LD1LB_1RA0LB_0RG0RF_0RA1LF_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LE_0RD1RB_1LA0RB_0LG0LF_0LA1RF_0RC---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1731_18 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD1LC_1RA0LD_0RD1RE_0RG0RD_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC0LF_1RD1RC_1LA0RD_0LD1LE_0LG0LD_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1731_19 : ~halts (TM_from_str "1RB1RE_1LC1LB_0RA0LD_0RA0LD_---0RF_1RG1RF_1RC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1RB_0LA0RD_0LA0RD_---0LF_1LG1LF_1LC0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1731_20 : ~halts (TM_from_str "1RB1RE_1LC1RA_1RD0LC_0LE0RB_1LA1RF_1LG---_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LA_1LD0RC_0RE0LB_1RA1LF_1RG---_0RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1731_21 : ~halts (TM_from_str "1RB1RE_1LC1RB_1RA1LD_1LB0LC_---0RF_0RC0RG_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1RC1LB_1LA1RD_1RB0RC_---0LF_0LC0LG_0LE0RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1731_22 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0RF_1LE1RG_1LF0LF_1RC0LE_0RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC---_1LD0LF_1RE1LG_1RF0RF_1LC0RE_0LA0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1731_23 : ~halts (TM_from_str "1RB1RE_1RC0LB_0LD0RG_1LE1LD_0RF1RB_---1RG_0RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RB_0RD0LG_1RE1RD_0LF1LB_---1LG_0LA1LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1731_24 : ~halts (TM_from_str "1RB1RE_1RC0LB_0LD0RG_1LE1LD_0RF1RB_0RA1RF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LE_1LC0RB_0RD0LG_1RE1RD_0LF1LB_0LA1LF_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
