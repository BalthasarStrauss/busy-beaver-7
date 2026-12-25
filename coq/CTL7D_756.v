(* CTL7D_756.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 756) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_756_00 : ~halts (TM_from_str "1RB0RG_0LC1LB_0LD1LB_1LE1LF_1RF---_0RA0RE_1RA0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RB_0RD1RB_1RE1RF_1LF---_0LA0LE_1LA0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_756_01 : ~halts (TM_from_str "1RB0RG_0LC1LB_0LE1LD_0LC1LC_1RF0RB_1RE0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RB_0RE1RD_0RC1RC_1LF0LB_1LE0LA_---1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_756_02 : ~halts (TM_from_str "1RB0RG_0LC1LB_0LE1LD_0RB1LC_1RF0RB_1RE0RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RB_0RE1RD_0LB1RC_1LF0LB_1LE0LA_---1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_756_03 : ~halts (TM_from_str "1RB0RG_0LC1LB_0LG1LD_1RE1LA_0RA1RF_1RB---_1RD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RB_0RG1RD_1LE1RA_0LA1LF_1LB---_1LD0LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_756_04 : ~halts (TM_from_str "1RB0RG_0LC1LB_1LD1LB_1RE0RC_1RA1LF_---1LE_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RB_1RD1RB_1LE0LC_1LA1RF_---1RE_1LD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_756_05 : ~halts (TM_from_str "1RB0RG_0LC1LB_1LD1LC_0RE0LA_1RG1RF_0RD1RE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RB_1RD1RC_0LE0RA_1LG1LF_0LD1LE_0RB---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_756_06 : ~halts (TM_from_str "1RB0RG_0LC1LB_1LD1RC_1RE0LB_1RA1LF_---1LE_1RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RB_1RD1LC_1LE0RB_1LA1RF_---1RE_1LD1LG") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_756_07 : ~halts (TM_from_str "1RB0RG_0LC1LB_1LE1LD_0LB---_0LF0LD_1RG1LC_0RA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RB_1RE1RD_0RB---_0RF0RD_1LG1RC_0LA0LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_756_08 : ~halts (TM_from_str "1RB0RG_0LC1LC_0LD1LC_1RE0LA_0RF0RA_1LB0RD_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RC_0RD1RC_1LE0RA_0LF0LA_1RB0LD_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_756_09 : ~halts (TM_from_str "1RB0RG_0LC1LD_---0RD_1LE1RA_1LF1LB_1RD0LE_1RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RD_---0LD_1RE1LA_1RF1RB_1LD0RE_1LD1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_756_10 : ~halts (TM_from_str "1RB0RG_0LC1LD_1LA1LA_1LC1RE_0RD1LF_---0LG_1RE0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RD_1RA1RA_1RC1LE_0LD1RF_---0RG_1LE0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_756_11 : ~halts (TM_from_str "1RB0RG_0LC1LD_1LD0LD_1RE1LF_1RA0RD_1RC0LB_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RD_1RD0RD_1LE1RF_1LA0LD_1LC0RB_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_756_12 : ~halts (TM_from_str "1RB0RG_0LC1LD_1LD1LB_1LE1LC_1RF0LB_---1LA_1RF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RD_1RD1RB_1RE1RC_1LF0RB_---1RA_1LF1LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_756_13 : ~halts (TM_from_str "1RB0RG_0LC1LD_1RA0LD_1LE1LB_0LF0LE_1RF0RC_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RD_1LA0RD_1RE1RB_0RF0RE_1LF0LC_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_756_14 : ~halts (TM_from_str "1RB0RG_0LC1LE_---0LD_1LA1LB_0RE0LF_1LG1RD_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RE_---0RD_1RA1RB_0LE0RF_1RG1LD_1LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_756_15 : ~halts (TM_from_str "1RB0RG_0LC1LE_---0LD_1LA1LB_1RE0LF_1LG1LG_1RA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RE_---0RD_1RA1RB_1LE0RF_1RG1RG_1LA1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_756_16 : ~halts (TM_from_str "1RB0RG_0LC1LE_1LF1RD_0RE---_1LC0LG_1RA0LB_0RD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RE_1RF1LD_0LE---_1RC0RG_1LA0RB_0LD0LF") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_756_17 : ~halts (TM_from_str "1RB0RG_0LC1LF_0RD1LD_1RE0LD_1RA1RD_---0LB_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RF_0LD1RD_1LE0RD_1LA1LD_---0RB_1RE0LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_756_18 : ~halts (TM_from_str "1RB0RG_0LC1LF_1LE0RD_1RC1RA_1RF0LF_0LB0RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RF_1RE0LD_1LC1LA_1LF0RF_0RB0LC_---0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_756_19 : ~halts (TM_from_str "1RB0RG_0LC1LF_1LE0RD_1RC1RA_1RG0LF_0LB0RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RF_1RE0LD_1LC1LA_1LG0RF_0RB0LC_---0LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_756_20 : ~halts (TM_from_str "1RB0RG_0LC1LG_0LD1LC_1RD0RE_0RF0LE_1LA1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RG_0RD1RC_1LD0LE_0LF0RE_1RA1LF_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_756_21 : ~halts (TM_from_str "1RB0RG_0LC1LG_0LD1LC_1RD0RE_0RF1LA_1LA1RF_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RG_0RD1RC_1LD0LE_0LF1RA_1RA1LF_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_756_22 : ~halts (TM_from_str "1RB0RG_0LC1LG_0RD1LC_---1LE_1RF0LB_1RA1RG_1RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1RG_0LD1RC_---1RE_1LF0RB_1LA1LG_1LF0RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_756_23 : ~halts (TM_from_str "1RB0RG_0LC1RA_---0RD_1LE1LG_0LF0LD_1LA1LF_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LA_---0LD_1RE1RG_0RF0RD_1RA1RF_1LC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_756_24 : ~halts (TM_from_str "1RB0RG_0LC1RA_---0RD_1LE1LG_0LF1RD_1LA1LF_1RC0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LG_0RC1LA_---0LD_1RE1RG_0RF1LD_1RA1RF_1LC0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
