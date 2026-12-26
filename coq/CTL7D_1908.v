(* CTL7D_1908.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1908) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1908_00 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD1RG_1LE1LD_1RA0LE_0RA1LG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD1LG_1RE1RD_1LA0RE_0LA1RG_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1908_01 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD1RG_1LE1LD_1RA0LE_0RA1RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD1LG_1RE1RD_1LA0RE_0LA1LF_---1RA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1908_02 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD1RG_1LE1LD_1RA0LE_0RA1RF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD1LG_1RE1RD_1LA0RE_0LA1LF_---1RF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1908_03 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD1RG_1LE1LD_1RA0LE_0RA1RF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD1LG_1RE1RD_1LA0RE_0LA1LF_---1LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1908_04 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD1RG_1LE1LD_1RA0LE_0RA1RF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0RD1LG_1RE1RD_1LA0RE_0LA1LF_---1LF") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1908_05 : ~halts (TM_from_str "1RB1RF_1RC0LB_0RD0RA_0RE---_1LE1RA_1LF1LG_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_0LD0LA_0LE---_1RE1LA_1RF1RG_1LB0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1908_06 : ~halts (TM_from_str "1RB1RF_1RC0LB_1LC0LD_1RE1LA_0RA0RG_0RC0RD_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_1RC0RD_1LE1RA_0LA0LG_0LC0LD_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1908_07 : ~halts (TM_from_str "1RB1RF_1RC0LB_1LC0LD_1RE1LA_0RA0RG_0RC0RD_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_1RC0RD_1LE1RA_0LA0LG_0LC0LD_1LE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1908_08 : ~halts (TM_from_str "1RB1RF_1RC0LB_1LC0LD_1RE1LA_0RA1LA_0RG0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_1RC0RD_1LE1RA_0LA1RA_0LG0LD_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1908_09 : ~halts (TM_from_str "1RB1RF_1RC0LB_1LC0LD_1RE1LA_0RA1RG_0RC0RD_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_1RC0RD_1LE1RA_0LA1LG_0LC0LD_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1908_10 : ~halts (TM_from_str "1RB1RF_1RC0LB_1LC0LD_1RE1LA_0RA1RG_0RC0RD_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_1RC0RD_1LE1RA_0LA1LG_0LC0LD_0RF---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1908_11 : ~halts (TM_from_str "1RB1RF_1RC0LB_1LD0RD_1RE1LB_1RA0RC_---1LG_1LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_1RD0LD_1LE1RB_1LA0LC_---1RG_1RA0LF") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1908_12 : ~halts (TM_from_str "1RB1RF_1RC0LB_1LD1RA_1LE0LD_1LB1RA_1RG---_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_1RD1LA_1RE0RD_1RB1LA_1LG---_1RB0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1908_13 : ~halts (TM_from_str "1RB1RF_1RC0LB_1LD1RA_1LE0LD_1LB1RG_1RE---_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_1RD1LA_1RE0RD_1RB1LG_1LE---_0LC1LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1908_14 : ~halts (TM_from_str "1RB1RF_1RC0LB_1LD1RA_1RC0LE_1LC0LE_1RG---_1LB0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_1RD1LA_1LC0RE_1RC0RE_1LG---_1RB0LB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1908_15 : ~halts (TM_from_str "1RB1RF_1RC0LB_1LD1RE_---1LB_0RG0RF_1RA0LE_0RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_1RD1LE_---1RB_0LG0LF_1LA0RE_0LA0LD") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1908_16 : ~halts (TM_from_str "1RB1RF_1RC0LB_1LD1RE_0RE1LE_0RA0LA_1RB0RG_1RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_1RD1LE_0LE1RE_0LA0RA_1LB0LG_1LD---") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1908_17 : ~halts (TM_from_str "1RB1RF_1RC0LB_1LD1RE_1RA1LB_1RG0RD_---0LE_1LD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_1RD1LE_1LA1RB_1LG0LD_---0RE_1RD1RF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1908_18 : ~halts (TM_from_str "1RB1RF_1RC0LB_1LD1RG_1LE1LD_1RA1RB_---0RC_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_1RD1LG_1RE1RD_1LA1LB_---0LC_0LE1LG") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1908_19 : ~halts (TM_from_str "1RB1RF_1RC0LB_1RD---_1LE1RA_1LF0LE_0LG0LF_1RG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RB_1LD---_1RE1LA_1RF0RE_0RG0RF_1LG0LB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1908_20 : ~halts (TM_from_str "1RB1RF_1RC0LC_0RD0LE_1LB1RG_1RA1RF_1LG---_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RC_0LD0RE_1RB1LG_1LA1LF_1RG---_1LA0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1908_21 : ~halts (TM_from_str "1RB1RF_1RC0LC_0RD0RA_1LE0LF_1LA---_1LD1LG_1LC0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RC_0LD0LA_1RE0RF_1RA---_1RD1RG_1RC0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1908_22 : ~halts (TM_from_str "1RB1RF_1RC0LC_1LD0RE_1LA1LC_0RF0LC_1RG0LF_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RC_1RD0LE_1RA1RC_0LF0RC_1LG0RF_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1908_23 : ~halts (TM_from_str "1RB1RF_1RC0LC_1LD0RG_---1LE_1RF0LB_0LD0RA_0LA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RC_1RD0LG_---1RE_1LF0RB_0RD0LA_0RA1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1908_24 : ~halts (TM_from_str "1RB1RF_1RC0LC_1LD1LC_1RF1LE_1RA0LB_---0RG_0LG0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LF_1LC0RC_1RD1RC_1LF1RE_1LA0RB_---0LG_0RG0LE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
