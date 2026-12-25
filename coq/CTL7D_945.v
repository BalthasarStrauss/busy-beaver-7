(* CTL7D_945.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 945) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_945_00 : ~halts (TM_from_str "1RB1LC_0RC1LB_1RD0LF_1RE1RG_1RF1RC_0LB0LA_0RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RB_1LD0RF_1LE1LG_1LF1LC_0RB0RA_0LF---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_945_01 : ~halts (TM_from_str "1RB1LC_0RC1LB_1RD1RE_0RE1LF_1LA0LB_---0LG_1RD0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RB_1LD1LE_0LE1RF_1RA0RB_---0RG_1LD0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_945_02 : ~halts (TM_from_str "1RB1LC_0RC1LD_1LD1LE_1LB0LD_0RF1LG_1RA1RF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RD_1RD1RE_1RB0RD_0LF1RG_1LA1LF_---1RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_945_03 : ~halts (TM_from_str "1RB1LC_0RC1LE_0LD0RF_1LB1LG_1LA0LF_1RB0LE_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RE_0RD0LF_1RB1RG_1RA0RF_1LB0RE_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_945_04 : ~halts (TM_from_str "1RB1LC_0RC1LE_1RD0LF_1RE1RA_1LA0RF_1RG0LC_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RE_1LD0RF_1LE1LA_1RA0LF_1LG0RC_0RA---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_945_05 : ~halts (TM_from_str "1RB1LC_0RC1LF_1RD0LD_1RE1LG_1LB0LF_0RA0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RF_1LD0RD_1LE1RG_1RB0RF_0LA0LC_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_945_06 : ~halts (TM_from_str "1RB1LC_0RC1LG_1LB1LD_1RE0LE_1RB1RF_1LA0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RG_1RB1RD_1LE0RE_1LB1LF_1RA0LB_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_945_07 : ~halts (TM_from_str "1RB1LC_0RC1LG_1LB1LD_1RE0LE_1RD1RF_1LA0RB_0LA---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RG_1RB1RD_1LE0RE_1LD1LF_1RA0LB_0RA---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_945_08 : ~halts (TM_from_str "1RB1LC_0RC1LG_1RD0LE_1RE1RB_1LF1LB_0LB1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1RG_1LD0RE_1LE1LB_1RF1RB_0RB1LA_---0LF") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_945_09 : ~halts (TM_from_str "1RB1LC_0RC1RA_0LD1RD_1LE0LE_0LF0RA_1LA1LG_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LA_0RD1LD_1RE0RE_0RF0LA_1RA1RG_0RB---") (RWL_mod_FAR 40000 20000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_945_10 : ~halts (TM_from_str "1RB1LC_0RC1RB_0RD1RG_1LE0LD_1LF1LE_1LA1LD_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LB_0LD1LG_1RE0RD_1RF1RE_1RA1RD_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_945_11 : ~halts (TM_from_str "1RB1LC_0RC1RB_1LD---_0LE0LD_1RE1LF_0RA1RG_1LE0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LB_1RD---_0RE0RD_1LE1RF_0LA1LG_1RE0LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_945_12 : ~halts (TM_from_str "1RB1LC_0RC1RB_1LD0LE_1LA0RB_1LD1LF_1LG1LC_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LB_1RD0RE_1RA0LB_1RD1RF_1RG1RC_0RE---") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_945_13 : ~halts (TM_from_str "1RB1LC_0RC1RB_1LD0RE_1LA0LF_1RC1RF_1RG0LC_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LB_1RD0LE_1RA0RF_1LC1LF_1LG0RC_0RF---") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_945_14 : ~halts (TM_from_str "1RB1LC_0RC1RB_1RD0RA_0RE0LF_1LC---_0RA1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LB_1LD0LA_0LE0RF_1RC---_0LA1RG_1RA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_945_15 : ~halts (TM_from_str "1RB1LC_0RC1RB_1RD0RA_0RE0LF_1LC---_1RD1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LB_1LD0LA_0LE0RF_1RC---_1LD1RG_1RA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_945_16 : ~halts (TM_from_str "1RB1LC_0RC1RB_1RD0RA_0RE0LF_1LF---_0RA1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LB_1LD0LA_0LE0RF_1RF---_0LA1RG_1RA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_945_17 : ~halts (TM_from_str "1RB1LC_0RC1RB_1RD0RA_0RE0LF_1LF---_1RD1LG_1LA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LB_1LD0LA_0LE0RF_1RF---_1LD1RG_1RA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_945_18 : ~halts (TM_from_str "1RB1LC_0RC1RB_1RD0RA_0RE0LG_0LF---_1LA1LG_0LB1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LB_1LD0LA_0LE0RG_0RF---_1RA1RG_0RB1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_945_19 : ~halts (TM_from_str "1RB1LC_0RC1RB_1RD0RA_0RE0LG_0LF---_1LA1LG_0RA1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LB_1LD0LA_0LE0RG_0RF---_1RA1RG_0LA1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_945_20 : ~halts (TM_from_str "1RB1LC_0RC1RB_1RD0RA_0RE0LG_0LF---_1LA1LG_1RD1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LB_1LD0LA_0LE0RG_0RF---_1RA1RG_1LD1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_945_21 : ~halts (TM_from_str "1RB1LC_0RC1RC_0RD1LF_1LD1RE_0RF1RA_---0LG_1RC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LC_0LD1RF_1RD1LE_0LF1LA_---0RG_1LC1RG") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_945_22 : ~halts (TM_from_str "1RB1LC_0RC1RC_1LD0LE_1LB0LA_1RF0RE_1RB1RG_0LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LC_1RD0RE_1RB0RA_1LF0LE_1LB1LG_0RD---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_945_23 : ~halts (TM_from_str "1RB1LC_0RC1RC_1RD0RD_1LA0LE_0LF1RA_0RD0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LC_1LD0LD_1RA0RE_0RF1LA_0LD0RG_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_945_24 : ~halts (TM_from_str "1RB1LC_0RC1RC_1RD0RD_1LA0LE_0LF1RA_1LB0LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LC_1LD0LD_1RA0RE_0RF1LA_1RB0RG_---1RD") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
