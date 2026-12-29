(* CTL7D_6191.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6191) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6191_00 : ~halts (TM_from_str "1RB0LC_1LA1RF_0LD---_0RD1RE_1LF1RG_0LD1LG_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_0RD---_0LD1LE_1RF1LG_0RD1RG_1RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6191_01 : ~halts (TM_from_str "1RB0LC_1LA1RF_0LD---_0RD1RE_1LF1RG_1LF1LG_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LF_0RD---_0LD1LE_1RF1LG_1RF1RG_1RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6191_02 : ~halts (TM_from_str "1RB0LC_1LC0LD_0RF1LA_1LE0RD_1LB---_0RG1RF_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC0RD_0LF1RA_1RE0LD_1RB---_0LG1LF_1RB0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6191_03 : ~halts (TM_from_str "1RB0LC_1LC1RB_0RD1LA_1LE0RB_0LF---_0LG0LD_1RG0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RC1LB_0LD1RA_1RE0LB_0RF---_0RG0RD_1LG0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6191_04 : ~halts (TM_from_str "1RB0LC_1RC0RE_0LD---_0RD1RE_1LF1RG_0LD1LG_1LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1LC0LE_0RD---_0LD1LE_1RF1LG_0RD1RG_1RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6191_05 : ~halts (TM_from_str "1RB0LD_1LC0LB_0RC0RA_1RE1LB_1RF1RG_1LD0RD_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0RB_0LC0LA_1LE1RB_1LF1LG_1RD0LD_---0LA") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6191_06 : ~halts (TM_from_str "1RB0LD_1LC0RA_---1LD_1LE1RA_1RF0LB_1RG1RF_0LE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LA_---1RD_1RE1LA_1LF0RB_1LG1LF_0RE0LD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6191_07 : ~halts (TM_from_str "1RB0LD_1RC0LE_1LA---_0LD1RA_1LE0RF_0RG1RB_0RB1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RE_1RA---_0RD1LA_1RE0LF_0LG1LB_0LB1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6191_08 : ~halts (TM_from_str "1RB0LD_1RC0LG_1LA0RC_1LB1LE_0LF0RE_0RB---_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0RG_1RA0LC_1RB1RE_0RF0LE_0LB---_0RA0LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6191_09 : ~halts (TM_from_str "1RB0LD_1RC1LF_1LA0RE_0LD1RB_0RB0RC_1LE0RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1RF_1RA0LE_0RD1LB_0LB0LC_1RE0LG_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6191_10 : ~halts (TM_from_str "1RB0LD_1RC1RA_1LA1RE_0RA1LD_0LF1RG_1LB1LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC1LA_1RA1LE_0LA1RD_0RF1LG_1RB1RF_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6191_11 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RD_0LA1RF_1LF1LD_0RG0LE_1RE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_0LC---_1RD0LD_0RA1LF_1RF1RD_0LG0RE_1LE0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6191_12 : ~halts (TM_from_str "1RB0LE_1LC---_0RE0LD_1RE0LG_1RF1LB_1RA0RF_0LG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC---_0LE0RD_1LE0RG_1LF1RB_1LA0LF_0RG0LA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6191_13 : ~halts (TM_from_str "1RB0LE_1LC0LD_0RG1LA_---0LE_1LF0LC_1LB0RE_0RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0RD_0LG1RA_---0RE_1RF0RC_1RB0LE_0LF1LG") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6191_14 : ~halts (TM_from_str "1RB0LE_1LC0RB_0LF1LD_1LE---_1LA0RG_0RA0LC_1LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LB_0RF1RD_1RE---_1RA0LG_0LA0RC_1RG0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6191_15 : ~halts (TM_from_str "1RB0LE_1LC0RB_1RA0LD_1LA1LF_0LC0RA_0LG1LG_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1RC0LB_1LA0RD_1RA1RF_0RC0LA_0RG1RG_0LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6191_16 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0RC_0RE0LG_1LF1RD_0LF1RB_1LG0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC---_0LD0LC_0LE0RG_1RF1LD_0RF1LB_1RG0RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6191_17 : ~halts (TM_from_str "1RB0LE_1RC0LA_1LD0LD_0RF1LE_1RF0LC_1LG0RD_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0RA_1RD0RD_0LF1RE_1LF0RC_1RG0LD_0RB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6191_18 : ~halts (TM_from_str "1RB0LE_1RC0RB_0LC1RD_1LE---_1RA0LF_0LG0RA_0RE1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LB_0RC1LD_1RE---_1LA0RF_0RG0LA_0LE1RF") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6191_19 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RF_0RC1LA_1LD0LC_1LE1RE_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LF_0LC1RA_1RD0RC_1RE1LE_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6191_20 : ~halts (TM_from_str "1RB0LF_0RC1LA_0RD0RB_1LE---_0LE1RA_1RD1LG_0RB0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_0LC1RA_0LD0LB_1RE---_0RE1LA_1LD1RG_0LB0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6191_21 : ~halts (TM_from_str "1RB0LF_1LC0RB_1LD1LA_0LC0LE_1RF0RA_1RG1RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LB_1RD1RA_0RC0RE_1LF0LA_1LG1LC_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6191_22 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RA1LA_1RE0RD_1LF1LD_---0LG_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC0LD_1LA1RA_1LE0LD_1RF1RD_---0RG_1RB0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6191_23 : ~halts (TM_from_str "1RB0LF_1LC1RE_1RF1LD_0RE0LA_0RG0RA_1RA0LC_1RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1RC1LE_1LF1RD_0LE0RA_0LG0LA_1LA0RC_1LA---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6191_24 : ~halts (TM_from_str "1RB0LF_1RC0LE_0RD0RC_1RE0LE_1LE1LA_0LG0RG_0RA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RF_1LC0RE_0LD0LC_1LE0RE_1RE1RA_0RG0LG_0LA---") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
