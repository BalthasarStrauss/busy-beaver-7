(* CTL7D_1854.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1854) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1854_00 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RE1LD_0LE0LC_1RE1LF_1RG1RA_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_1LE1RD_0RE0RC_1LE1RF_1LG1LA_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1854_01 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RF1LD_1RD1LE_---0LC_1RA0LG_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_1LF1RD_1LD1RE_---0RC_1LA0RG_1RD1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1854_02 : ~halts (TM_from_str "1RB1RF_1LC1LB_1RF1LD_1RD1LE_---0LC_1RA0LG_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RB_1LF1RD_1LD1RE_---0RC_1LA0RG_1LD1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1854_03 : ~halts (TM_from_str "1RB1RF_1LC1LC_0LD0LB_1RE1RG_0RA0LF_1LB1RD_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RC_0RD0RB_1LE1LG_0LA0RF_1RB1LD_0LE---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1854_04 : ~halts (TM_from_str "1RB1RF_1LC1LC_0LD0LC_1RE0LB_0RA1RG_1LG---_0RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RC_0RD0RC_1LE0RB_0LA1LG_1RG---_0LD0RG") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1854_05 : ~halts (TM_from_str "1RB1RF_1LC1LC_1RE1LD_1LC0LB_---0LA_1RG0LB_0RA1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RC_1LE1RD_1RC0RB_---0RA_1LG0RB_0LA1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1854_06 : ~halts (TM_from_str "1RB1RF_1LC1LD_---1LD_1LE0LA_1RA1LG_1LB1RE_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RD_---1RD_1RE0RA_1LA1RG_1RB1LE_0RB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1854_07 : ~halts (TM_from_str "1RB1RF_1LC1LD_---1LD_1LE0LA_1RA1LG_1LB1RE_0LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RD_---1RD_1RE0RA_1LA1RG_1RB1LE_0RC0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1854_08 : ~halts (TM_from_str "1RB1RF_1LC1LD_---1LD_1LE0LA_1RA1LG_1LC1RE_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RD_---1RD_1RE0RA_1LA1RG_1RC1LE_0RB0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1854_09 : ~halts (TM_from_str "1RB1RF_1LC1LD_0LE0LD_0RA0LC_1RE0RA_---1RG_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RD_0RE0RD_0LA0RC_1LE0LA_---1LG_1LC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1854_10 : ~halts (TM_from_str "1RB1RF_1LC1LD_0LE0LD_1RC0LC_1RE0RA_---1RG_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RD_0RE0RD_1LC0RC_1LE0LA_---1LG_1LC1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1854_11 : ~halts (TM_from_str "1RB1RF_1LC1LD_0LG0LD_0LE0LC_1RE0RA_---1RG_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RD_0RG0RD_0RE0RC_1LE0LA_---1LG_0LA1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1854_12 : ~halts (TM_from_str "1RB1RF_1LC1LD_0LG0LD_0LE0LC_1RE0RA_---1RG_1RD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RD_0RG0RD_0RE0RC_1LE0LA_---1LG_1LD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1854_13 : ~halts (TM_from_str "1RB1RF_1LC1LD_0RA0LD_1LE0LB_1RA1RD_1RC0RG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RD_0LA0RD_1RE0RB_1LA1LD_1LC0LG_1RE---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1854_14 : ~halts (TM_from_str "1RB1RF_1LC1LD_0RA0LD_1LE0LB_1RA1RD_1RC1RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RD_0LA0RD_1RE0RB_1LA1LD_1LC1LG_1LF---") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1854_15 : ~halts (TM_from_str "1RB1RF_1LC1LD_0RB1LB_0LE0RC_1RF0LC_0RA1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RD_0LB1RB_0RE0LC_1LF0RC_0LA1LG_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1854_16 : ~halts (TM_from_str "1RB1RF_1LC1LD_0RE1RB_1LE0LB_1RA0LD_1RE0RG_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RD_0LE1LB_1RE0RB_1LA0RD_1LE0LG_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1854_17 : ~halts (TM_from_str "1RB1RF_1LC1LD_1LA0LB_0RF0RE_---1RA_0RG0LB_1LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RD_1RA0RB_0LF0LE_---1LA_0LG0RB_1RC1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1854_18 : ~halts (TM_from_str "1RB1RF_1LC1LD_1LA0LB_1LB0RE_0LF1RD_1RA0LG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RD_1RA0RB_1RB0LE_0RF1LD_1LA0RG_---1RF") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1854_19 : ~halts (TM_from_str "1RB1RF_1LC1LD_1RB0LD_0LE0LC_1RE0RA_---1RG_0RA1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RD_1LB0RD_0RE0RC_1LE0LA_---1LG_0LA1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1854_20 : ~halts (TM_from_str "1RB1RF_1LC1LD_1RE0LD_1RC0LB_1RA1RE_0RG---_0RD1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RD_1LE0RD_1LC0RB_1LA1LE_0LG---_0LD1LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1854_21 : ~halts (TM_from_str "1RB1RF_1LC1LD_1RE0LD_1RC1LB_---1RA_0RG1RC_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RD_1LE0RD_1LC1RB_---1LA_0LG1LC_0RA0LF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1854_22 : ~halts (TM_from_str "1RB1RF_1LC1LE_---0LD_1RA0LF_1LG0RA_1RE1LC_0LD0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_---0RD_1LA0RF_1RG0LA_1LE1RC_0RD0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1854_23 : ~halts (TM_from_str "1RB1RF_1LC1LE_---0LD_1RA0LF_1LG0RA_1RE1LC_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_---0RD_1LA0RF_1RG0LA_1LE1RC_1LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1854_24 : ~halts (TM_from_str "1RB1RF_1LC1LE_---1RD_1RE1RD_1LF1LB_0RA0LG_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1RC1RE_---1LD_1LE1LD_1RF1RB_0LA0RG_1RF0RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
