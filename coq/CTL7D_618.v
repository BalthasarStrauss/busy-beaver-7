(* CTL7D_618.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 618) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_618_00 : ~halts (TM_from_str "1RB0RD_1LC1LD_1LE0LD_0LB0LF_0RA0LG_0RG---_1LF1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RD_1RE0RD_0RB0RF_0LA0RG_0LG---_1RF1LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_618_01 : ~halts (TM_from_str "1RB0RD_1LC1LD_1LE0RB_0RE1RG_0LF0LC_1RA0LD_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RD_1RE0LB_0LE1LG_0RF0RC_1LA0RD_---0LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_618_02 : ~halts (TM_from_str "1RB0RD_1LC1LD_1RA1LC_1LE1RA_1LB1LF_1LG0RB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RD_1LA1RC_1RE1LA_1RB1RF_1RG0LB_---0RE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_618_03 : ~halts (TM_from_str "1RB0RD_1LC1LD_1RD1LB_1LE1RA_0LF0LB_0RA0LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RD_1LD1RB_1RE1LA_0RF0RB_0LA0RG_1RC---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_618_04 : ~halts (TM_from_str "1RB0RD_1LC1LE_---0RA_1LE0LB_1LF0LD_0RG1LE_0RD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_---0LA_1RE0RB_1RF0RD_0LG1RE_0LD1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_618_05 : ~halts (TM_from_str "1RB0RD_1LC1LE_0RA0LB_1RA0LE_1LD0LF_0LG1RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_0LA0RB_1LA0RE_1RD0RF_0RG1LD_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_618_06 : ~halts (TM_from_str "1RB0RD_1LC1LE_0RA0LD_0LE1LD_1RC1LF_1RD0LG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_0LA0RD_0RE1RD_1LC1RF_1LD0RG_---0LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_618_07 : ~halts (TM_from_str "1RB0RD_1LC1LE_0RD0LB_1RG1RA_1LB1RF_---0RB_0LF0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_0LD0RB_1LG1LA_1RB1LF_---0LB_0RF0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_618_08 : ~halts (TM_from_str "1RB0RD_1LC1LE_1LA0LD_1RE0LF_0RE1RF_0RB1LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_1RA0RD_1LE0RF_0LE1LF_0LB1RG_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_618_09 : ~halts (TM_from_str "1RB0RD_1LC1LE_1LD1LB_0RE0LF_0LC1RA_0LG1LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_1RD1RB_0LE0RF_0RC1LA_0RG1RA_---0LD") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_618_10 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_0RC---_1LE1LF_1RG0LF_1RF0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_1LA0RB_0LC---_1RE1RF_1LG0RF_1LF0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_618_11 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RA1RF_1LB0RB_0RG1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_1LA0RB_1LA1LF_1RB0LB_0LG1LA_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_618_12 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RC1RF_0LC1LC_1RG---_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_1LA0RB_1LC1LF_0RC1RC_1LG---_0RE1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_618_13 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA0LB_1RE1LD_1LC0LF_1LG1RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_1LA0RB_1LE1RD_1RC0RF_1RG1LC_---0RC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_618_14 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA1LC_1RA0LE_1LD0LF_1LG1RC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_1LA1RC_1LA0RE_1RD0RF_1RG1LC_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_618_15 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RA1LC_1RA0LE_1LD0LF_1LG1RD_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_1LA1RC_1LA0RE_1RD0RF_1RG1LD_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_618_16 : ~halts (TM_from_str "1RB0RD_1LC1LE_1RD1LC_0RF0LB_1RA1LB_---1RG_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RE_1LD1RC_0LF0RB_1LA1RB_---1LG_0LB1LG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_618_17 : ~halts (TM_from_str "1RB0RD_1LC1LF_---0LD_1RE0LB_1RA1RE_1LD0LG_1LD0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RF_---0RD_1LE0RB_1LA1LE_1RD0RG_1RD0LA") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_618_18 : ~halts (TM_from_str "1RB0RD_1LC1LF_---0LD_1RE0LB_1RA1RE_1LD0RG_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RF_---0RD_1LE0RB_1LA1LE_1RD0LG_0RF1RG") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_618_19 : ~halts (TM_from_str "1RB0RD_1LC1LF_0LD1LB_1RC0LE_1RA---_0LG0RA_0RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RF_0RD1RB_1LC0RE_1LA---_0RG0LA_0LE0RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_618_20 : ~halts (TM_from_str "1RB0RD_1LC1LF_1LA1RA_1RE0LE_0RF1LG_1LC1RE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RF_1RA1LA_1LE0RE_0LF1RG_1RC1LE_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_618_21 : ~halts (TM_from_str "1RB0RD_1LC1LF_1LD0LC_1RE0LB_1RA0RD_1LG1LB_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RF_1RD0RC_1LE0RB_1LA0LD_1RG1RB_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_618_22 : ~halts (TM_from_str "1RB0RD_1LC1LF_1RA0LB_1RE---_1RG1RF_1RB0LC_0RA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RF_1LA0RB_1LE---_1LG1LF_1LB0RC_0LA0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_618_23 : ~halts (TM_from_str "1RB0RD_1LC1LG_0LA1RA_1LE0RC_1LF---_0LB1LE_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_0RA1LA_1RE0LC_1RF---_0RB1RE_0RB1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_618_24 : ~halts (TM_from_str "1RB0RD_1LC1LG_1LD0RD_0LE1LD_1RF0LF_0RB1LA_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LD_1RC1RG_1RD0LD_0RE1RD_1LF0RF_0LB1RA_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
