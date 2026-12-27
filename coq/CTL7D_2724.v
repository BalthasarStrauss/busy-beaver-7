(* CTL7D_2724.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2724) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2724_00 : ~halts (TM_from_str "1RB1LF_1LC0RD_1RA0RD_1RC0LE_1LD0LF_1LG1LE_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LD_1LA0LD_1LC0RE_1RD0RF_1RG1RE_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2724_01 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LE1LD_1LB0RA_1LF0LB_1LA0LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_1RE1RD_1RB0LA_1RF0RB_1RA0RD_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2724_02 : ~halts (TM_from_str "1RB1LF_1LC0RG_1LE1LD_1LB0RA_1RD0LB_1LA0LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC0LG_1RE1RD_1RB0LA_1LD0RB_1RA0RD_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2724_03 : ~halts (TM_from_str "1RB1LF_1LC1LB_1RD0LB_1RE1RD_0LF0RC_0LC1LG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RB_1LD0RB_1LE1LD_0RF0LC_0RC1RG_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2724_04 : ~halts (TM_from_str "1RB1LF_1LC1LB_1RD1LA_0RE1RD_0LA0RE_1LG0LC_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1RB_1LD1RA_0LE1LD_0RA0LE_1RG0RC_0LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2724_05 : ~halts (TM_from_str "1RB1LF_1LC1RA_1RD0LC_1LE0LF_0LB0LE_---1RG_0RB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LA_1LD0RC_1RE0RF_0RB0RE_---1LG_0LB0LA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2724_06 : ~halts (TM_from_str "1RB1LF_1LC1RD_1LF1RD_0RB1LE_---0RA_0LG0RG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1RC1LD_1RF1LD_0LB1RE_---0LA_0RG0LG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2724_07 : ~halts (TM_from_str "1RB1LF_1RC0LE_0RD0RG_1RE0LF_1LA1LB_1RA1RD_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RE_0LD0LG_1LE0RF_1RA1RB_1LA1LD_0LB---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2724_08 : ~halts (TM_from_str "1RB1LF_1RC0LF_1LD0LG_1LE1LD_0RA0LC_1RG0LE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0RF_1RD0RG_1RE1RD_0LA0RC_1LG0RE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2724_09 : ~halts (TM_from_str "1RB1LF_1RC0RG_0RD1RE_1LB0RE_1LA0RF_0LD0LA_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC0LG_0LD1LE_1RB0LE_1RA0LF_0RD0RA_---0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2724_10 : ~halts (TM_from_str "1RB1LF_1RC1LA_1RD0RC_1RE0LB_0LF0RG_0RB1LE_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RA_1LD0LC_1LE0RB_0RF0LG_0LB1RE_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2724_11 : ~halts (TM_from_str "1RB1LF_1RC1LE_1RD0RC_1LD0LE_0LF1LA_0RB1LG_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1RE_1LD0LC_1RD0RE_0RF1RA_0LB1RG_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2724_12 : ~halts (TM_from_str "1RB1LF_1RC1RC_1LD0LA_1LE1LD_1RF0LC_---0RG_1RB1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LC_1RD0RA_1RE1RD_1LF0RC_---0LG_1LB1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2724_13 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LC1LD_1LA0LB_1LC1RA_0LG0RB_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LE_1RC1RD_1RA0RB_1RC1LA_0RG0LB_---1RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2724_14 : ~halts (TM_from_str "1RB1LF_1RC1RF_0RD1RD_1LE0RE_0LB0LA_1LE1LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RF_1LC1LF_0LD1LD_1RE0LE_0RB0RA_1RE1RG_---1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2724_15 : ~halts (TM_from_str "1RB1LG_0LC---_1LD1LC_1RE0LC_1RG1RF_1RE0RD_1RA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0RC---_1RD1RC_1LE0RC_1LG1LF_1LE0LD_1LA0LG") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2724_16 : ~halts (TM_from_str "1RB1LG_0RC0LA_0LD0LA_1RE1LD_0RF1RB_1LA1RF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RA_0RD0RA_1LE1RD_0LF1LB_1RA1LF_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2724_17 : ~halts (TM_from_str "1RB1LG_0RC0LC_1LD1RE_1LB---_1RF0RE_0LF0LA_1LG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RC_1RD1LE_1RB---_1LF0LE_0RF0RA_1RG0RB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2724_18 : ~halts (TM_from_str "1RB1LG_0RC0LE_1RD1RA_1LE---_1LA1LF_0LA1LE_1RF0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0RE_1LD1LA_1RE---_1RA1RF_0RA1RE_1LF0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2724_19 : ~halts (TM_from_str "1RB1LG_0RC0RC_1LD0RF_1LE0LE_1LA0LD_1RB0LF_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LC_1RD0LF_1RE0RE_1RA0RD_1LB0RF_0RB---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2724_20 : ~halts (TM_from_str "1RB1LG_0RC0RF_1LD1RB_0LE0LA_---1LA_1LC0LA_0LA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC0LF_1RD1LB_0RE0RA_---1RA_1RC0RA_0RA0RF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2724_21 : ~halts (TM_from_str "1RB1LG_0RC1RE_1LD0RA_1LE0LD_1RF1LD_---0RC_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_0LC1LE_1RD0LA_1RE0RD_1LF1RD_---0LC_1LA1LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2724_22 : ~halts (TM_from_str "1RB1LG_1LC0RA_1LE1RD_0LF0RB_0LF0LC_1LA0RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LA_1RE1LD_0RF0LB_0RF0RC_1RA0LB_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2724_23 : ~halts (TM_from_str "1RB1LG_1LC1LB_---1LD_0LE0LD_1RF1RA_1RE0RE_1LD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1RB_---1RD_0RE0RD_1LF1LA_1LE0LE_1RD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2724_24 : ~halts (TM_from_str "1RB1LG_1LC1RA_1LA0LD_1LE1LD_1LF0RB_1RG1LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC1LA_1RA0RD_1RE1RD_1RF0LB_1LG1RB_---0LC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
