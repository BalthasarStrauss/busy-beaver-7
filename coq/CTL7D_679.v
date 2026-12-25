(* CTL7D_679.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 679) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_679_00 : ~halts (TM_from_str "1RB0RE_1LC1RF_1LF1LD_1RA0LF_---1RF_1RG0LD_1RA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1RF1RD_1LA0RF_---1LF_1LG0RD_1LA0LB") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_679_01 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA0LD_0LB0LE_1RC1LD_0RG---_0LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1LA0RD_0RB0RE_1LC1RD_0LG---_0RE0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_679_02 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA0LD_0LB0LE_1RC1LD_1RG---_1RA1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1LA0RD_0RB0RE_1LC1RD_1LG---_1LA1LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_679_03 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA0LD_0LB0RG_0LD0RD_1RB---_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1LA0RD_0RB0LG_0RD0LD_1LB---_1RB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_679_04 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA0LD_0LB0RG_0LF0RD_0LG---_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1LA0RD_0RB0LG_0RF0LD_0RG---_1RB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_679_05 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA0LD_0LB0RG_0LF0RD_1RB---_1LB1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1LA0RD_0RB0LG_0RF0LD_1LB---_1RB1LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_679_06 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RA1LD_0LB1LF_1LC1RE_0LG0LC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1LA1RD_0RB1RF_1RC1LE_0RG0RC_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_679_07 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RE0LD_1LC0LD_1RA1LE_0RE1RG_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1LE0RD_1RC0RD_1LA1RE_0LE1LG_1LC---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_679_08 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RE0LD_1LC0LD_1RA1LE_1LA1RG_0RD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1LE0RD_1RC0RD_1LA1RE_1RA1LG_0LD---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_679_09 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RF1LD_1RC1LE_0LD0LE_0RA0RG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1LF1RD_1LC1RE_0RD0RE_0LA0LG_---0RC") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_679_10 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RF1LD_1RC1LE_0LD0LE_0RA1RG_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LF_1LF1RD_1LC1RE_0RD0RE_0LA1LG_---0RB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_679_11 : ~halts (TM_from_str "1RB0RE_1LC1RG_---1LD_1LE1LF_1RA0LD_1LB0LE_1LG0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_---1RD_1RE1RF_1LA0RD_1RB0RE_1RG0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_679_12 : ~halts (TM_from_str "1RB0RE_1LC1RG_---1LD_1LE1LF_1RA0LD_1LB0LE_1RB0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_---1RD_1RE1RF_1LA0RD_1RB0RE_1LB0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_679_13 : ~halts (TM_from_str "1RB0RE_1LC1RG_---1LD_1RA0LF_1LG1RA_1RE0LD_0LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_---1RD_1LA0RF_1RG1LA_1LE0RD_0RF0LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_679_14 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LD1LB_1LE1RD_1RF0LE_0RA0LD_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_0RD1RB_1RE1LD_1LF0RE_0LA0RD_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_679_15 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LD1LB_1LE1RD_1RF0LE_0RA0LD_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_0RD1RB_1RE1LD_1LF0RE_0LA0RD_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_679_16 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LD1LB_1LE1RD_1RF0LE_0RA0LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_0RD1RB_1RE1LD_1LF0RE_0LA0RG_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_679_17 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LD1LB_1LE1RD_1RF0LE_0RA0LG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_0RD1RB_1RE1LD_1LF0RE_0LA0RG_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_679_18 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LD1LB_1LE1RD_1RF0LE_0RA1LE_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_0RD1RB_1RE1LD_1LF0RE_0LA1RE_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_679_19 : ~halts (TM_from_str "1RB0RE_1LC1RG_0LD1LB_1LE1RD_1RF0LE_0RA1LE_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_0RD1RB_1RE1LD_1LF0RE_0LA1RE_---1LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_679_20 : ~halts (TM_from_str "1RB0RE_1LC1RG_0RA0LD_0LB0LC_1RF---_1LB1LF_1RF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_0LA0RD_0RB0RC_1LF---_1RB1RF_1LF0LC") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_679_21 : ~halts (TM_from_str "1RB0RE_1LC1RG_0RA1LD_1LB0LD_---0RF_1RA0LF_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_0LA1RD_1RB0RD_---0LF_1LA0RF_0RE0RF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_679_22 : ~halts (TM_from_str "1RB0RE_1LC1RG_0RD1LB_---1RA_1LF1RE_0LC0RD_0RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_0LD1RB_---1LA_1RF1LE_0RC0LD_0LA0RG") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_679_23 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LA1RD_0RA0LE_1RD0LF_0RB1LE_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1RA1LD_0LA0RE_1LD0RF_0LB1RE_---1LE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_679_24 : ~halts (TM_from_str "1RB0RE_1LC1RG_1LD1LB_1LE0LE_1RF0LE_0RA0LG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LE_1RC1LG_1RD1RB_1RE0RE_1LF0RE_0LA0RG_---1LC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
