(* CTL7D_1289.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1289) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1289_00 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LA0LB_0RA0RE_0LF0LA_0RA0LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_1RA0RB_0LA0LE_0RF0RA_0LA0RC_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1289_01 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LA0LB_0RA0RE_0LF0LE_0RA0LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_1RA0RB_0LA0LE_0RF0RE_0LA0RC_0RF---") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1289_02 : ~halts (TM_from_str "1RB1LG_1LC0RD_1LE0LD_0RB0LF_0LF1RC_1LA1LG_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_1RE0RD_0LB0RF_0RF1LC_1RA1RG_1RC---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1289_03 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RA1LA_---1RE_1RF0RF_0RC0LG_0LF1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_1LA1RA_---1LE_1LF0LF_0LC0RG_0RF1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1289_04 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RD0LC_1RE0LA_0LF0RC_1RA0RF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_1LD0RC_1LE0RA_0RF0LC_1LA0LF_---1RE") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1289_05 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RE1LA_---0RE_1RF0LA_1RA1RE_0RE1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_1LE1RA_---0LE_1LF0RA_1LA1LE_0LE1RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1289_06 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RE1LA_---0RE_1RF0LA_1RA1RE_1LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_1LE1RA_---0LE_1LF0RA_1LA1LE_1RA1RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1289_07 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RE1LA_---0RE_1RF0LA_1RA1RE_1RG1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_1LE1RA_---0LE_1LF0RA_1LA1LE_1LG1RC") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1289_08 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RE1LA_0LC1LD_0RF---_1LE1RB_1RF0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_1LE1RA_0RC1RD_0LF---_1RE1LB_1LF0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1289_09 : ~halts (TM_from_str "1RB1LG_1LC0RD_1RF1LA_0RE0RE_1LB0RC_---1LA_0LA1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LD_1LF1RA_0LE0LE_1RB0LC_---1RA_0RA1RC") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1289_10 : ~halts (TM_from_str "1RB1LG_1LC0RE_---0LD_1LA1RB_1RF1RE_1RG0LA_0LC1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_---0RD_1RA1LB_1LF1LE_1LG0RA_0RC1RA") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1289_11 : ~halts (TM_from_str "1RB1LG_1LC0RE_---1LD_1LA0LD_1LF1RE_0RF1LA_1LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_---1RD_1RA0RD_1RF1LE_0LF1RA_1RC0RF") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1289_12 : ~halts (TM_from_str "1RB1LG_1LC0RE_---1LD_1LA0RG_1LF1RE_0LC1LA_0LD0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_---1RD_1RA0LG_1RF1LE_0RC1RA_0RD0RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1289_13 : ~halts (TM_from_str "1RB1LG_1LC0RE_---1LD_1LA1RD_1RB0RF_1RC0LD_1RE0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_---1RD_1RA1LD_1LB0LF_1LC0RD_1LE0RA") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1289_14 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LA0LD_1LA1LE_0RF1RB_---1LD_1LD0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_0RA0RD_1RA1RE_0LF1LB_---1RD_1RD0RB") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1289_15 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LD1LB_1LA0LD_1RF0RD_1LC0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_0RD1RB_1RA0RD_1LF0LD_1RC0LB_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1289_16 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LD1LC_1RA0LA_0RC1RF_1LD0RB_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_0RD1RC_1LA0RA_0LC1LF_1RD0LB_1RB---") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1289_17 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LE0RD_---1LB_0RF1LA_1RG0LC_0LD1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_0RE0LD_---1RB_0LF1RA_1LG0RC_0RD1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1289_18 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LE1LD_0LB1LA_1RF1RD_0RA0LC_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_0RE1RD_0RB1RA_1LF1LD_0LA0RC_1LF---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1289_19 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LF0LD_1LA0LC_1LA1RA_---1RE_0LA0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_0RF0RD_1RA0RC_1RA1LA_---1LE_0RA0LF") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1289_20 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LF1LD_1RB1LC_0RB1RD_1RA0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_0RF1RD_1LB1RC_0LB1LD_1LA0RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1289_21 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LF1LD_1RB1LC_0RB1RD_1RD0LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_0RF1RD_1LB1RC_0LB1LD_1LD0RA_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1289_22 : ~halts (TM_from_str "1RB1LG_1LC0RE_0LF1LD_1RB1LC_1LD1RD_1RA0LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_0RF1RD_1LB1RC_1RD1LD_1LA0RA_---0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1289_23 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LA0LD_1LB1LD_1RB1RF_0RB1RB_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1RA0RD_1RB1RD_1LB1LF_0LB1LB_0LB---") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1289_24 : ~halts (TM_from_str "1RB1LG_1LC0RE_1LD0LB_1RB1LF_0LA0RA_1LG---_1RB1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RG_1RC0LE_1RD0RB_1LB1RF_0RA0LA_1RG---_1LB1RC") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
