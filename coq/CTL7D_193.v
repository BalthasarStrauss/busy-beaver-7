(* CTL7D_193.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 193) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_193_00 : ~halts (TM_from_str "1RB---_1LC0RD_1LD0LD_0RE0LC_0LB1LF_0RG0RA_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RD0RD_0LE0RC_0RB1RF_0LG0LA_1RA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_193_01 : ~halts (TM_from_str "1RB---_1LC0RD_1LD0LD_0RE0LC_0LB1RF_0RG0RA_1LA1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RD0RD_0LE0RC_0RB1LF_0LG0LA_1RA1RD") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_193_02 : ~halts (TM_from_str "1RB---_1LC0RD_1LD0LD_0RE0LC_0LB1RF_0RG0RA_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RD0RD_0LE0RC_0RB1LF_0LG0LA_1RA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_193_03 : ~halts (TM_from_str "1RB---_1LC0RD_1LD1LA_0LF1RE_0RB0LE_0RA0LG_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RD1RA_0RF1LE_0LB0RE_0LA0RG_0LC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_193_04 : ~halts (TM_from_str "1RB---_1LC0RD_1LD1LC_1RE1RF_1RG1RB_0RC1LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RD1RC_1LE1LF_1LG1LB_0LC1RG_1LA0RG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_193_05 : ~halts (TM_from_str "1RB---_1LC0RD_1LF0LD_1LE0RG_0LB0LG_0RB1LD_1LA1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RF0RD_1RE0LG_0RB0RG_0LB1RD_1RA1LC") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_193_06 : ~halts (TM_from_str "1RB---_1LC0RD_1LG1LA_0RF0RE_1RF0LC_0LE1RB_1LE1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1RG1RA_0LF0LE_1LF0RC_0RE1LB_1RE1RB") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_193_07 : ~halts (TM_from_str "1RB---_1LC0RD_1RF0LD_0RE0LC_0LB1RF_1RG0RC_1RB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LD_1LF0RD_0LE0RC_0RB1LF_1LG0LC_1LB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_193_08 : ~halts (TM_from_str "1RB---_1LC0RE_0LA1LD_1RB0LF_0RB1LD_1LG0LE_0LE1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RA1RD_1LB0RF_0LB1RD_1RG0RE_0RE1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_193_09 : ~halts (TM_from_str "1RB---_1LC0RE_0LD0LC_0LE0LF_1LA1RF_1RG0RA_1LC0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD0RC_0RE0RF_1RA1LF_1LG0LA_1RC0LA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_193_10 : ~halts (TM_from_str "1RB---_1LC0RE_0LD1LB_1RA0LB_0LD0RF_0RG1RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD1RB_1LA0RB_0RD0LF_0LG1LE_1LB---") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_193_11 : ~halts (TM_from_str "1RB---_1LC0RE_0LD1LC_1RA1RE_0LG0RF_0LB1RD_1RD0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD1RC_1LA1LE_0RG0LF_0RB1LD_1LD0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_193_12 : ~halts (TM_from_str "1RB---_1LC0RE_0LD1LC_1RA1RF_0RC1RD_1RG0RE_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD1RC_1LA1LF_0LC1LD_1LG0LE_0LC0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_193_13 : ~halts (TM_from_str "1RB---_1LC0RE_0LD1LC_1RA1RF_1RA1RD_1RG0RE_0RC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RD1RC_1LA1LF_1LA1LD_1LG0LE_0LC0RG") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_193_14 : ~halts (TM_from_str "1RB---_1LC0RE_0LE0RD_0RB0LD_1RF0LF_0RB0LG_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RE0LD_0LB0RD_1LF0RF_0LB0RG_1RD1RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_193_15 : ~halts (TM_from_str "1RB---_1LC0RE_0LE1RD_0RB0LD_1RF0LF_0RB0LG_1LD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RE1LD_0LB0RD_1LF0RF_0LB0RG_1RD1RA") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_193_16 : ~halts (TM_from_str "1RB---_1LC0RE_0LF1LD_1RE1LD_0RB1RE_0LA0LG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RF1RD_1LE1RD_0LB1LE_0RA0RG_1RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_193_17 : ~halts (TM_from_str "1RB---_1LC0RE_0LF1LD_1RE1LD_0RB1RE_0LA0LG_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RF1RD_1LE1RD_0LB1LE_0RA0RG_1RC1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_193_18 : ~halts (TM_from_str "1RB---_1LC0RE_0LF1RD_1RE1LD_0RB1RE_0LA0LG_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RF1LD_1LE1RD_0LB1LE_0RA0RG_1RC0RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_193_19 : ~halts (TM_from_str "1RB---_1LC0RE_0LF1RD_1RE1LD_0RB1RE_0LA0LG_1LC1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RF1LD_1LE1RD_0LB1LE_0RA0RG_1RC1LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_193_20 : ~halts (TM_from_str "1RB---_1LC0RE_0LG0LD_1LE0LA_1RB1RF_0RB0LF_1RB1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0RG0RD_1RE0RA_1LB1LF_0LB0RF_1LB1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_193_21 : ~halts (TM_from_str "1RB---_1LC0RE_0RB1LD_1LC0RB_1RG1LF_0LB0LF_1RA0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0LB1RD_1RC0LB_1LG1RF_0RB0RF_1LA0RF") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_193_22 : ~halts (TM_from_str "1RB---_1LC0RE_0RF1LD_0LE0LE_1RA0LC_1RG0LA_1LF1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_0LF1RD_0RE0RE_1LA0RC_1LG0RA_1RF1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_193_23 : ~halts (TM_from_str "1RB---_1LC0RE_1LA0LD_0LC0RD_0RF1RG_1LG1RF_1RB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RA0RD_0RC0LD_0LF1LG_1RG1LF_1LB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_193_24 : ~halts (TM_from_str "1RB---_1LC0RE_1LA0LD_1LB0LF_1RB1RF_0RG1RB_1LD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB---_1RC0LE_1RA0RD_1RB0RF_1LB1LF_0LG1LB_1RD0LE") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
