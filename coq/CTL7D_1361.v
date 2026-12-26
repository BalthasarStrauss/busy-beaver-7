(* CTL7D_1361.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1361) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1361_00 : ~halts (TM_from_str "1RB1RA_1LC1LF_1RD0LC_0LE0LD_0RF1LC_0RG0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RF_1LD0RC_0RE0RD_0LF1RC_0LG0LA_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1361_01 : ~halts (TM_from_str "1RB1RA_1LC1LG_---0LD_1LE0LD_0RF0LD_1RG1RE_1RA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_---0RD_1RE0RD_0LF0RD_1LG1LE_1LA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1361_02 : ~halts (TM_from_str "1RB1RA_1LC1LG_0LD0LC_0RE0LB_1RF1LF_0RA0RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_0RD0RC_0LE0RB_1LF1RF_0LA0LD_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1361_03 : ~halts (TM_from_str "1RB1RA_1LC1LG_0LD0LC_0RE0LB_1RF1LF_0RA0RD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_0RD0RC_0LE0RB_1LF1RF_0LA0LD_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1361_04 : ~halts (TM_from_str "1RB1RA_1LC1LG_0LD0LC_0RE0LB_1RF1RA_0RA0RD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_0RD0RC_0LE0RB_1LF1LA_0LA0LD_---0RD") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1361_05 : ~halts (TM_from_str "1RB1RA_1LC1LG_0LD0LC_0RE0LB_1RF1RA_0RA0RD_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_0RD0RC_0LE0RB_1LF1LA_0LA0LD_---1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1361_06 : ~halts (TM_from_str "1RB1RA_1LC1LG_0LD0LC_0RE1RB_1RF0LD_1RD0RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_0RD0RC_0LE1LB_1LF0RD_1LD0LA_---1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1361_07 : ~halts (TM_from_str "1RB1RA_1LC1LG_0LD0LC_1LE1RB_0RF0LD_1RG1RE_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_0RD0RC_1RE1LB_0LF0RD_1LG1LE_---0LA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1361_08 : ~halts (TM_from_str "1RB1RA_1LC1LG_0RE0LD_0LB0LD_1RA1RF_0RC---_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_0LE0RD_0RB0RD_1LA1LF_0LC---_0RA1RB") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1361_09 : ~halts (TM_from_str "1RB1RA_1LC1LG_1LD0LC_1RE0LC_1LA1RF_0RD1RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_1RD0RC_1LE0RC_1RA1LF_0LD1LA_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1361_10 : ~halts (TM_from_str "1RB1RA_1LC1LG_1LD0LC_1RE0LC_1LE1RF_0RD1LA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_1RD0RC_1LE0RC_1RE1LF_0LD1RA_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1361_11 : ~halts (TM_from_str "1RB1RA_1LC1LG_1LD0LC_1RE0LC_1LE1RF_0RD1RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_1RD0RC_1LE0RC_1RE1LF_0LD1LA_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1361_12 : ~halts (TM_from_str "1RB1RA_1LC1LG_1LD0LC_1RE0LC_1LF1RF_0RD1RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_1RD0RC_1LE0RC_1RF1LF_0LD1LA_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1361_13 : ~halts (TM_from_str "1RB1RA_1LC1LG_1RD0LB_1RG0RE_0RF---_1LD1RD_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_1LD0RB_1LG0LE_0LF---_1RD1LD_0RA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1361_14 : ~halts (TM_from_str "1RB1RA_1LC1LG_1RD0LB_1RG0RE_1RF---_0RC0LG_0LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_1LD0RB_1LG0LE_1LF---_0LC0RG_0RA0LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1361_15 : ~halts (TM_from_str "1RB1RA_1LC1LG_1RE0LD_0RC0LF_1LA0RD_0LA0LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_1LE0RD_0LC0RF_1RA0LD_0RA0RF_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1361_16 : ~halts (TM_from_str "1RB1RA_1LC1LG_1RE0LD_1LC0LD_1LE1RF_0RC1RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_1LE0RD_1RC0RD_1RE1LF_0LC1LA_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1361_17 : ~halts (TM_from_str "1RB1RA_1LC1LG_1RE0LD_1LC0LD_1LF1RF_0RC1RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_1LE0RD_1RC0RD_1RF1LF_0LC1LA_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1361_18 : ~halts (TM_from_str "1RB1RA_1LC1LG_1RE0LD_1LC0LD_1RA1RF_0RC1RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1RG_1LE0RD_1RC0RD_1LA1LF_0LC1LA_---1RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1361_19 : ~halts (TM_from_str "1RB1RA_1LC1RA_0LG0LD_0RE1LG_1RF---_0RE1LA_0LD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LA_0RG0RD_0LE1RG_1LF---_0LE1RA_0RD0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1361_20 : ~halts (TM_from_str "1RB1RA_1LC1RA_1LD0LD_1LE1LG_0LF0LE_1RF0RA_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LA_1RD0RD_1RE1RG_0RF0RE_1LF0LA_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1361_21 : ~halts (TM_from_str "1RB1RA_1LC1RA_1LE0LD_1LC0RE_1RF0LG_0LA0RD_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LA_1RE0RD_1RC0LE_1LF0RG_0RA0LD_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1361_22 : ~halts (TM_from_str "1RB1RA_1LC1RA_1LG1LD_1RE0RG_---0RF_1RB1LF_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LA_1RG1RD_1LE0LG_---0LF_1LB1RF_1LD0RC") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1361_23 : ~halts (TM_from_str "1RB1RA_1LC1RB_0LD1LD_1RE0LF_0RD1LA_0LD1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LB_0RD1RD_1LE0RF_0LD1RA_0RD1RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1361_24 : ~halts (TM_from_str "1RB1RA_1LC1RB_0LD1LD_1RE0LF_0RD1RA_0LD1LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LA_1RC1LB_0RD1RD_1LE0RF_0LD1LA_0RD1RG_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
