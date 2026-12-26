(* CTL7D_2164.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 2164) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2164_00 : ~halts (TM_from_str "1RB0LA_1LC1RG_1RE0LD_1LC0LC_0RA1RF_0RG---_1RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1RC1LG_1LE0RD_1RC0RC_0LA1LF_0LG---_1LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2164_01 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0RG_1RF0LE_1LA0RC_1RE0RD_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC---_1RD0LG_1LF0RE_1RA0LC_1LE0LD_1LF0LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2164_02 : ~halts (TM_from_str "1RB0LA_1RC0RG_1RD1LF_0LE1RF_1RA1LE_1LB1RF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC0LG_1LD1RF_0RE1LF_1LA1RE_1RB1LF_---1LE") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2164_03 : ~halts (TM_from_str "1RB0LA_1RC1LE_1RD1LG_1RE0RF_0LB1LA_---0RC_1RG1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RE_1LD1RG_1LE0LF_0RB1RA_---0LC_1LG1LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2164_04 : ~halts (TM_from_str "1RB0LA_1RC1LF_1LD1RF_1RF1LE_1LB0LD_0RG0RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RA_1LC1RF_1RD1LF_1LF1RE_1RB0RD_0LG0LA_---1RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2164_05 : ~halts (TM_from_str "1RB0LB_0LC0RA_1RD1LB_0LE0LC_1RG1RF_0RE---_1LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC0LA_1LD1RB_0RE0RC_1LG1LF_0LE---_1RA0LD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2164_06 : ~halts (TM_from_str "1RB0LB_0LC1LB_1RD1LC_0RE1RA_0RA0RF_---1RG_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0RC1RB_1LD1RC_0LE1LA_0LA0LF_---1LG_0LC1LG") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2164_07 : ~halts (TM_from_str "1RB0LB_0RC0LC_0RD0LA_1RE1RA_1LF0RB_0LA1LG_1LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0RC_0LD0RA_1LE1LA_1RF0LB_0RA1RG_1RF---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2164_08 : ~halts (TM_from_str "1RB0LB_0RC0RA_1RD0LD_1RE0LG_1LF1LB_0LC1LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC0LA_1LD0RD_1LE0RG_1RF1RB_0RC1RF_---0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2164_09 : ~halts (TM_from_str "1RB0LB_0RC1LA_1LD0LE_0LA0LG_1RE0RF_0RD1RG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RA_1RD0RE_0RA0RG_1LE0LF_0LD1LG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2164_10 : ~halts (TM_from_str "1RB0LB_0RC1LD_1RD1RF_1LE1LD_0RC0LE_---0RG_1RA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_0LC1RD_1LD1LF_1RE1RD_0LC0RE_---0LG_1LA1LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2164_11 : ~halts (TM_from_str "1RB0LB_1LA0LC_1LG0RD_1LE1RC_1RF---_1LB0RC_1LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RA0RC_1RG0LD_1RE1LC_1LF---_1RB0LC_1RD0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2164_12 : ~halts (TM_from_str "1RB0LB_1LC0LF_1LD1LC_1RE0LB_---1RF_0RG0LE_1RA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0RF_1RD1RC_1LE0RB_---1LF_0LG0RE_1LA0LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_2164_13 : ~halts (TM_from_str "1RB0LB_1LC0RF_0RA1LD_0LE0RE_1LF1RB_0LC0LG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC0LF_0LA1RD_0RE0LE_1RF1LB_0RC0RG_1LC---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2164_14 : ~halts (TM_from_str "1RB0LB_1LC1LA_0RC1RD_1RF0RE_1LE1RB_---0RG_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RA_0LC1LD_1LF0LE_1RE1LB_---0LG_0LD1RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2164_15 : ~halts (TM_from_str "1RB0LB_1LC1LD_---1LA_1RG1LE_1RF1LB_1LE0RD_1RF0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RD_---1RA_1LG1RE_1LF1RB_1RE0LD_1LF0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2164_16 : ~halts (TM_from_str "1RB0LB_1LC1LF_---0LD_1RE0LA_1RF0LC_1LD1RG_0LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RF_---0RD_1LE0RA_1LF0RC_1RD1LG_0RB0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2164_17 : ~halts (TM_from_str "1RB0LB_1LC1LG_1LD0LB_0RE1RD_1LF1RE_1LA0LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1RG_1RD0RB_0LE1LD_1RF1LE_1RA0RD_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2164_18 : ~halts (TM_from_str "1RB0LB_1LC1RD_---1LD_1RE0LF_1RG0RF_0RA0LD_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LD_---1RD_1LE0RF_1LG0LF_0LA0RD_1LA0RB") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2164_19 : ~halts (TM_from_str "1RB0LB_1LC1RE_1RD0LC_1LD0RA_0RF1RG_1LE1RA_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LE_1LD0RC_1RD0LA_0LF1LG_1RE1LA_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2164_20 : ~halts (TM_from_str "1RB0LB_1RC0LA_0RD1RG_1RE1LG_0RF0RD_1LC1RB_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_0LD1LG_1LE1RG_0LF0LD_1RC1LB_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2164_21 : ~halts (TM_from_str "1RB0LB_1RC0LA_1LB0RD_1RE---_1RG1RF_1RA0LC_1RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1RB0LD_1LE---_1LG1LF_1LA0RC_1LF1RG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2164_22 : ~halts (TM_from_str "1RB0LB_1RC0LA_1RD0LA_1LA0RE_1RF0RC_1LE0RG_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RA_1LD0RA_1RA0LE_1LF0LC_1RE0LG_1RD---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2164_23 : ~halts (TM_from_str "1RB0LB_1RC0LD_1LB0RE_1LF0RB_0RF0RG_1LA1RF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0RD_1RB0LE_1RF0LB_0LF0LG_1RA1LF_---1LC") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_2164_24 : ~halts (TM_from_str "1RB0LB_1RC0RB_1LD0LE_0RG0LA_---1LF_1LF1LC_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1LC0LB_1RD0RE_0LG0RA_---1RF_1RF1RC_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
