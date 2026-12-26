(* CTL7D_1286.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1286) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1286_00 : ~halts (TM_from_str "1RB1LG_1LC0LA_1RD0LC_0RE---_0LC1RF_1LA1RF_1RG1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_1LD0RC_0LE---_0RC1LF_1RA1LF_1LG1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1286_01 : ~halts (TM_from_str "1RB1LG_1LC0LA_1RD0LC_0RE---_1LF1RE_0RC1LG_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_1LD0RC_0LE---_1RF1LE_0LC1RG_0RA1RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1286_02 : ~halts (TM_from_str "1RB1LG_1LC0LA_1RD0LD_1LE0RF_1RF0LB_0RC0RE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_1LD0RD_1RE0LF_1LF0RB_0LC0LE_1RD---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1286_03 : ~halts (TM_from_str "1RB1LG_1LC0LA_1RD1LC_1LE0RC_---1LF_1LG1LC_1LE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_1LD1RC_1RE0LC_---1RF_1RG1RC_1RE0RB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1286_04 : ~halts (TM_from_str "1RB1LG_1LC0LA_1RE0LD_0RC0LF_1LB1RD_---1RC_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RA_1LE0RD_0LC0RF_1RB1LD_---1LC_0RC1RA") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1286_05 : ~halts (TM_from_str "1RB1LG_1LC0LB_1RD1LA_---0RE_0RF0LA_0LB1RE_1RG1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RB_1LD1RA_---0LE_0LF0RA_0RB1LE_1LG1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1286_06 : ~halts (TM_from_str "1RB1LG_1LC0LB_1RE0RD_---1RC_1LF1RA_1LB1LF_0RB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RB_1LE0LD_---1LC_1RF1LA_1RB1RF_0LB1LG") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1286_07 : ~halts (TM_from_str "1RB1LG_1LC0LB_1RE1LD_1RB0LC_---1RF_1RG1RA_0RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RB_1LE1RD_1LB0RC_---1LF_1LG1LA_0LB1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1286_08 : ~halts (TM_from_str "1RB1LG_1LC0LC_0LA1LD_1RE1LC_---0RF_1LG0RG_1LB0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RC_0RA1RD_1LE1RC_---0LF_1RG0LG_1RB0LD") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1286_09 : ~halts (TM_from_str "1RB1LG_1LC0LC_1RE1LD_0LB1LA_0RF0RC_1RA0LC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RC_1LE1RD_0RB1RA_0LF0LC_1LA0RC_---1RE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1286_10 : ~halts (TM_from_str "1RB1LG_1LC0LC_1RF1RD_0RC0RE_1LA0LF_1LE0LE_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RC_1LF1LD_0LC0LE_1RA0RF_1RE0RE_1RD---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1286_11 : ~halts (TM_from_str "1RB1LG_1LC0LD_0LE1LD_1LB0RF_1RA0LA_1RA1LB_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RD_0RE1RD_1RB0LF_1LA0RA_1LA1RB_---0RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1286_12 : ~halts (TM_from_str "1RB1LG_1LC0LD_1LA1LD_1LE0RF_1LC1RG_1RA0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RD_1RA1RD_1RE0LF_1RC1LG_1LA0RA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1286_13 : ~halts (TM_from_str "1RB1LG_1LC0LD_1LB1RD_0LA0RE_0RC0RF_0RE0LG_1LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RD_1RB1LD_0RA0LE_0LC0LF_0LE0RG_1RE---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1286_14 : ~halts (TM_from_str "1RB1LG_1LC0LD_1LE1LD_0RB0RF_1LF1RG_1RA0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RD_1RE1RD_0LB0LF_1RF1LG_1LA0RA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1286_15 : ~halts (TM_from_str "1RB1LG_1LC0LD_1LF1LD_0LE0RF_0RB0LA_1RA0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RD_1RF1RD_0RE0LF_0LB0RA_1LA0RA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1286_16 : ~halts (TM_from_str "1RB1LG_1LC0LD_1LF1LD_0LE0RF_0RB1RF_1RA0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RD_1RF1RD_0RE0LF_0LB1LF_1LA0RA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1286_17 : ~halts (TM_from_str "1RB1LG_1LC0LD_1RF1LA_0LF1RE_0RB0RC_1LB0RD_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RD_1LF1RA_0RF1LE_0LB0LC_1RB0LD_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1286_18 : ~halts (TM_from_str "1RB1LG_1LC0LE_---1LD_0RB1LE_0LF0RF_1RA0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_---1RD_0LB1RE_0RF0LF_1LA0RA_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1286_19 : ~halts (TM_from_str "1RB1LG_1LC0LE_---1RD_1RF1LB_1RD0LD_1LA0LG_1RD0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_---1LD_1LF1RB_1LD0RD_1RA0RG_1LD0LE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1286_20 : ~halts (TM_from_str "1RB1LG_1LC0LE_0LD0LB_0RA0LB_1LA0RF_1RD---_1RE1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_0RD0RB_0LA0RB_1RA0LF_1LD---_1LE1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1286_21 : ~halts (TM_from_str "1RB1LG_1LC0LE_0LD0LB_0RA0LB_1LA0RF_1RD---_1RE1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_0RD0RB_0LA0RB_1RA0LF_1LD---_1LE1LD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1286_22 : ~halts (TM_from_str "1RB1LG_1LC0LE_0LE1LD_1LB1LE_1RA0RF_1RA0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_0RE1RD_1RB1RE_1LA0LF_1LA0RA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1286_23 : ~halts (TM_from_str "1RB1LG_1LC0LE_0LF0RD_1LB1LE_0LC0RF_1RA0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_0RF0LD_1RB1RE_0RC0LF_1LA0RA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1286_24 : ~halts (TM_from_str "1RB1LG_1LC0LE_0LF1LD_0RB1LC_0LF0RF_1RA0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0RE_0RF1RD_0LB1RC_0RF0LF_1LA0RA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
