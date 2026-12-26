(* CTL7D_1122.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1122) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1122_00 : ~halts (TM_from_str "1RB1LE_1LC1LA_---0LD_1RE1RB_0RF0LB_1RG0LD_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RA_---0RD_1LE1LB_0LF0RB_1LG0RD_1RB1LG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1122_01 : ~halts (TM_from_str "1RB1LE_1LC1LA_---1RD_1RB1RE_1LF0RG_0LA1LB_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RA_---1LD_1LB1LE_1RF0LG_0RA1RB_0LC1RF") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1122_02 : ~halts (TM_from_str "1RB1LE_1LC1LA_0LF1LD_0RE1LC_1LG0RD_1RD0LA_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RA_0RF1RD_0LE1RC_1RG0LD_1LD0RA_1RB---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1122_03 : ~halts (TM_from_str "1RB1LE_1LC1LA_0RA0LD_1LB0LG_0RF---_0RC1RC_1RE1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RA_0LA0RD_1RB0RG_0LF---_0LC1LC_1LE1RE") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1122_04 : ~halts (TM_from_str "1RB1LE_1LC1LA_1LA0RD_1RC1LD_0LF0LG_---1RA_1LD0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RA_1RA0LD_1LC1RD_0RF0RG_---1LA_1RD0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1122_05 : ~halts (TM_from_str "1RB1LE_1LC1LA_1RD1LC_1LB0RC_1LG0LF_1LC0LA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RA_1LD1RC_1RB0LC_1RG0RF_1RC0RA_---0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1122_06 : ~halts (TM_from_str "1RB1LE_1LC1LA_1RD1LC_1LB0RC_1LG0LF_1LC0LA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RA_1LD1RC_1RB0LC_1RG0RF_1RC0RA_---1RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1122_07 : ~halts (TM_from_str "1RB1LE_1LC1LB_0RD0LB_1LA1RD_0RB1LF_---0RG_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RB_0LD0RB_1RA1LD_0LB1RF_---0LG_0LC1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1122_08 : ~halts (TM_from_str "1RB1LE_1LC1LB_0RD0LB_1LA1RD_0RF0LG_0RC1RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RB_0LD0RB_1RA1LD_0LF0RG_0LC1LF_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1122_09 : ~halts (TM_from_str "1RB1LE_1LC1LB_0RD0LB_1LA1RD_0RF1LG_0RC1RF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RB_0LD0RB_1RA1LD_0LF1RG_0LC1LF_---0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1122_10 : ~halts (TM_from_str "1RB1LE_1LC1LB_0RD0LB_1LA1RD_0RF1LG_0RC1RF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RB_0LD0RB_1RA1LD_0LF1RG_0LC1LF_---0LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1122_11 : ~halts (TM_from_str "1RB1LE_1LC1LB_0RD0LB_1LA1RD_1LC1LF_---0RG_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RB_0LD0RB_1RA1LD_1RC1RF_---0LG_0LC1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1122_12 : ~halts (TM_from_str "1RB1LE_1LC1LB_0RD0LB_1LA1RD_1RD1LF_---0RG_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RB_0LD0RB_1RA1LD_1LD1RF_---0LG_0LC1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1122_13 : ~halts (TM_from_str "1RB1LE_1LC1LB_0RD0LB_1LA1RD_1RE1LF_---0RG_0RC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RB_0LD0RB_1RA1LD_1LE1RF_---0LG_0LC1LG") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1122_14 : ~halts (TM_from_str "1RB1LE_1LC1LB_0RF1RD_0RF0LA_1LA0LG_1LA1RC_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RB_0LF1LD_0LF0RA_1RA0RG_1RA1LC_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1122_15 : ~halts (TM_from_str "1RB1LE_1LC1LB_1LD0LB_0RA0RG_1RF1LD_---1RD_0LA0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RB_1RD0RB_0LA0LG_1LF1RD_---1LD_0RA0LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1122_16 : ~halts (TM_from_str "1RB1LE_1LC1LB_1LD0LB_0RA1RE_0RF1RF_0RG1RD_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RB_1RD0RB_0LA1LE_0LF1LF_0LG1LD_---1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1122_17 : ~halts (TM_from_str "1RB1LE_1LC1LB_1LD0RB_0LE0LD_1RE0RF_1LA1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RB_1RD0LB_0RE0RD_1LE0LF_1RA1LG_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1122_18 : ~halts (TM_from_str "1RB1LE_1LC1LB_1RA0LD_1LB1LG_1RF0LE_0RE0RA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RB_1LA0RD_1RB1RG_1LF0RE_0LE0LA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1122_19 : ~halts (TM_from_str "1RB1LE_1LC1LB_1RA0LD_1LE0LG_1RF1LE_1LB0RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RB_1LA0RD_1RE0RG_1LF1RE_1RB0LE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1122_20 : ~halts (TM_from_str "1RB1LE_1LC1LB_1RD0LB_---1RA_0RD1RF_0RA1RG_1LC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RB_1LD0RB_---1LA_0LD1LF_0LA1LG_1RC1LE") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1122_21 : ~halts (TM_from_str "1RB1LE_1LC1LC_1RE1LD_1LC0LB_0RG1RF_0RA1RE_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RC_1LE1RD_1RC0RB_0LG1LF_0LA1LE_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1122_22 : ~halts (TM_from_str "1RB1LE_1LC1LD_1LE0RB_1RC1RF_1LA0LA_0RG0RD_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RD_1RE0LB_1LC1LF_1RA0RA_0LG0LD_---1LA") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1122_23 : ~halts (TM_from_str "1RB1LE_1LC1LE_---1LD_1LA1LG_0LF0RA_1RG0LA_0RE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RE_---1RD_1RA1RG_0RF0LA_1LG0RA_0LE0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1122_24 : ~halts (TM_from_str "1RB1LE_1LC1LE_0RD0LB_1LB1RE_0RF0RG_---0LD_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_1RC1RE_0LD0RB_1RB1LE_0LF0LG_---0RD_1LA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
