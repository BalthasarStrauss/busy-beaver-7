(* CTL7D_6252.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 6252) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6252_00 : ~halts (TM_from_str "1RB---_0LC1LD_1LB1LA_0LG0RE_0RE1RF_1LC0RF_1RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0RC1RD_1RB1RA_0RG0LE_0LE1LF_1RC0LF_1LE0LG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6252_01 : ~halts (TM_from_str "1RB---_0RC0LC_0LD1RC_1LE0RF_1LG0LA_0RB1RF_0LD0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0RC_0RD1LC_1RE0LF_1RG0RA_0LB1LF_0RD0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6252_02 : ~halts (TM_from_str "1RB---_0RC0RG_0RD1LF_1LC1LE_0LE1RA_1LB---_1RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC0LG_0LD1RF_1RC1RE_0RE1LA_1RB---_1LF0LB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6252_03 : ~halts (TM_from_str "1RB---_0RC1LE_1LD1LF_0LD1RA_1LE1RC_0RB0RG_1RE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RE_1RD1RF_0RD1LA_1RE1LC_0LB0LG_1LE0LF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_6252_04 : ~halts (TM_from_str "1RB---_0RC1LF_1RD0RG_1RE0RC_1LB0LE_1RE0RE_1RC1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_0LC1RF_1LD0LG_1LE0LC_1RB0RE_1LE0LE_1LC1LA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6252_05 : ~halts (TM_from_str "1RB---_1LB0LC_1LD0RF_1RE0LB_0RF0RE_0RG1RF_1RA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RB0RC_1RD0LF_1LE0RB_0LF0LE_0LG1LF_1LA1LC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6252_06 : ~halts (TM_from_str "1RB---_1LC0RD_0LE1LA_0RB1LD_1LF0RG_0LC1RG_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0RE1RA_0LB1RD_1RF0LG_0RC1LG_1LA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6252_07 : ~halts (TM_from_str "1RB---_1LC0RD_0RA1RD_0LG1LE_0RF1RE_1LG0LD_0RC1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_0LA1LD_0RG1RE_0LF1LE_1RG0RD_0LC1RF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6252_08 : ~halts (TM_from_str "1RB---_1LC1RD_0LG1LA_1LF1LE_0LC0RB_1RA0RE_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC1LD_0RG1RA_1RF1RE_0RC0LB_1LA0LE_1RE0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6252_09 : ~halts (TM_from_str "1RB---_1RC0LB_0RD1LC_1LE0RF_0LE1LB_0RG1RF_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RB_0LD1RC_1RE0LF_0RE1RB_0LG1LF_1LA0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6252_10 : ~halts (TM_from_str "1RB---_1RC0LF_1LD1RA_0RC0LE_0RD0LD_0RA0LG_1RF1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0RF_1RD1LA_0LC0RE_0LD0RD_0LA0RG_1LF1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6252_11 : ~halts (TM_from_str "1RB---_1RC0RB_1LC1LD_1LE1RB_0LF0RB_0LG0LA_1LE0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LB_1RC1RD_1RE1LB_0RF0LB_0RG0RA_1RE0LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6252_12 : ~halts (TM_from_str "1RB---_1RC0RE_1LD1RE_0LC0LE_1LG0LF_1RF1RA_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC0LE_1RD1LE_0RC0RE_1RG0RF_1LF1LA_1RC0LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6252_13 : ~halts (TM_from_str "1RB---_1RC1LG_1LD0LA_0LD1RE_0RC0RF_0RE1LG_0LB0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1LC1RG_1RD0RA_0RD1LE_0LC0LF_0LE1RG_0RB0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6252_14 : ~halts (TM_from_str "1RB0LB_1LC1RF_0RD1LD_0RE0LG_---1LA_0RA1RB_0RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RB_1RC1LF_0LD1RD_0LE0RG_---1RA_0LA1LB_0LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6252_15 : ~halts (TM_from_str "1RB0LC_0RC1RE_0LD0RA_1LB0LF_0LC1LD_1LA1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_0LC1LE_0RD0LA_1RB0RF_0RC1RD_1RA1RG_0RB---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6252_16 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1LG_0RD1RE_1LF1RB_1LF1RC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD1RG_0LD1LE_1RF1LB_1RF1LC_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6252_17 : ~halts (TM_from_str "1RB0LC_1LA0RE_0LD1RG_0RD1RE_1LF1RB_1LC1LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LE_0RD1LG_0LD1LE_1RF1LB_1RC1RB_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6252_18 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD---_0RD1RE_1LF1RB_0RE1LB_1LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LG_0RD---_0LD1LE_1RF1LB_0LE1RB_1RE0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6252_19 : ~halts (TM_from_str "1RB0LC_1LA0RG_0LD---_0RD1RE_1LF1RG_0RE1LB_0RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA0LG_0RD---_0LD1LE_1RF1LG_0LE1RB_0LA0RF") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6252_20 : ~halts (TM_from_str "1RB0LC_1LA1RE_0RD0LF_1RE---_1RB1RC_1LE0LG_0LA1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RC_1RA1LE_0LD0RF_1LE---_1LB1LC_1RE0RG_0RA1RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6252_21 : ~halts (TM_from_str "1RB0LD_1LC---_0LD0LC_1RE1LD_1RF0RG_0RA0LG_0RF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC---_0RD0RC_1LE1RD_1LF0LG_0LA0RG_0LF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6252_22 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LG1LD_0LE---_0RA1LB_1LG1RG_0LG1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1RC0LF_1RG1RD_0RE---_0LA1RB_1RG1LG_0RG1LE") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6252_23 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RG_1LF0LE_1RE1RB_1LD1LD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LA_1RA0LG_1RF0RE_1LE1LB_1RD1RD_---0LC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_6252_24 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA1RF_0LD1RE_0RB1LF_1LG---_0RE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA1LF_0RD1LE_0LB1RF_1RG---_0LE0LG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
