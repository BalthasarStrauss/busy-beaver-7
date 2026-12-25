(* CTL7D_894.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 894) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_894_00 : ~halts (TM_from_str "1RB1LB_1LC1LE_1RA0LD_1LE0LG_1RF1LE_1LA0RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RE_1LA0RD_1RE0RG_1LF1RE_1RA0LE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_894_01 : ~halts (TM_from_str "1RB1LB_1LC1LF_0LG0LD_1RE0LB_1RF0RC_1LA0RE_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RF_0RG0RD_1LE0RB_1LF0LC_1RA0LE_0RD---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_894_02 : ~halts (TM_from_str "1RB1LB_1LC1LF_0RE1LD_1RE---_1LF0RC_0LD0LG_1LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RF_0LE1RD_1LE---_1RF0LC_0RD0RG_1RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_894_03 : ~halts (TM_from_str "1RB1LB_1LC1LF_1RE0RD_1RF0LB_1LB0RC_1LA1RG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RF_1LE0LD_1LF0RB_1RB0LC_1RA1LG_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_894_04 : ~halts (TM_from_str "1RB1LB_1LC1LG_---0LD_1RE0LE_0RF1LC_1LA1RE_0LD1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RG_---0RD_1LE0RE_0LF1RC_1RA1LE_0RD1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_894_05 : ~halts (TM_from_str "1RB1LB_1LC1LG_---0LD_1RE1LD_0RF1RE_1LA1RF_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RG_---0RD_1LE1RD_0LF1LE_1RA1LF_0RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_894_06 : ~halts (TM_from_str "1RB1LB_1LC1LG_---0LD_1RE1LD_0RF1RE_1LA1RF_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RG_---0RD_1LE1RD_0LF1LE_1RA1LF_0RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_894_07 : ~halts (TM_from_str "1RB1LB_1LC1LG_---1LD_1RE0LD_1RE0RF_1LA1RF_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RG_---1RD_1LE0RD_1LE0LF_1RA1LF_0RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_894_08 : ~halts (TM_from_str "1RB1LB_1LC1LG_1LA1RD_0RC1LE_---0LF_1RD0LD_0LF1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RG_1RA1LD_0LC1RE_---0RF_1LD0RD_0RF1LA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_894_09 : ~halts (TM_from_str "1RB1LB_1LC1LG_1RD0LC_0RE---_0LC1RF_1LA1RF_0LA0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RG_1LD0RC_0LE---_0RC1LF_1RA1LF_0RA0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_894_10 : ~halts (TM_from_str "1RB1LB_1LC1LG_1RD0LC_0RE---_1LF1RE_0RC1LB_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1RG_1LD0RC_0LE---_1RF1LE_0LC1RB_0RA0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_894_11 : ~halts (TM_from_str "1RB1LB_1LC1RB_0LA0LD_1RE0LD_0RF0RG_0RB1RD_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LB_0RA0RD_1LE0RD_0LF0LG_0LB1LD_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_894_12 : ~halts (TM_from_str "1RB1LB_1LC1RB_0LE0LD_0LC0RF_1RF1LD_1RG---_1RA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LB_0RE0RD_0RC0LF_1LF1RD_1LG---_1LA0LA") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_894_13 : ~halts (TM_from_str "1RB1LB_1LC1RB_0LF1LD_1LA1LE_---0LC_1RG0LC_0RF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LB_0RF1RD_1RA1RE_---0RC_1LG0RC_0LF1LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_894_14 : ~halts (TM_from_str "1RB1LB_1LC1RB_0LF1LD_1LE1LF_0RF1RG_1RE0LC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LB_0RF1RD_1RE1RF_0LF1LG_1LE0RC_---1RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_894_15 : ~halts (TM_from_str "1RB1LB_1LC1RB_1RE1LD_1LB0LC_1RF0RD_---1RG_0RG0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LB_1LE1RD_1RB0RC_1LF0LD_---1LG_0LG0LA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_894_16 : ~halts (TM_from_str "1RB1LB_1LC1RC_---0LD_1LE0LA_0RF1LF_1LD0RG_1RF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LC_---0RD_1RE0RA_0LF1RF_1RD0LG_1LF1LG") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_894_17 : ~halts (TM_from_str "1RB1LB_1LC1RC_1RE1LD_1LA0LA_0LG0RF_---0RG_1LC1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LC_1LE1RD_1RA0RA_0RG0LF_---0LG_1RC1LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_894_18 : ~halts (TM_from_str "1RB1LB_1LC1RC_1RE1LD_1LA0LA_1LA0RF_---0RG_0RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LC_1LE1RD_1RA0RA_1RA0LF_---0LG_0LA1LB") (RWL_mod_FAR 20000 10000 8 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_894_19 : ~halts (TM_from_str "1RB1LB_1LC1RD_0LB0LD_1LE0LG_1RF1LE_1LA0RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LD_0RB0RD_1RE0RG_1LF1RE_1RA0LE_---0LC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_894_20 : ~halts (TM_from_str "1RB1LB_1LC1RD_0LB0LD_1LE0LG_1RF1LE_1LA0RE_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LD_0RB0RD_1RE0RG_1LF1RE_1RA0LE_---1RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_894_21 : ~halts (TM_from_str "1RB1LB_1LC1RD_1LA0LC_0RC0RE_1LF1RE_1LG0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LD_1RA0RC_0LC0LE_1RF1LE_1RG0RA_---0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_894_22 : ~halts (TM_from_str "1RB1LB_1LC1RD_1LG1LD_0RB1LE_---0LF_1RD0LD_1RA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LD_1RG1RD_0LB1RE_---0RF_1LD0RD_1LA0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_894_23 : ~halts (TM_from_str "1RB1LB_1LC1RD_1LG1RA_0RB1LE_---0LF_1RD0LD_0LF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LD_1RG1LA_0LB1RE_---0RF_1LD0RD_0RF0LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_894_24 : ~halts (TM_from_str "1RB1LB_1LC1RD_1LG1RA_0RB1LE_---0LF_1RD0LD_0LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RB_1RC1LD_1RG1LA_0LB1RE_---0RF_1LD0RD_0RF1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
