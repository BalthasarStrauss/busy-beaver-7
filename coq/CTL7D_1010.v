(* CTL7D_1010.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 1010) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1010_00 : ~halts (TM_from_str "1RB1LD_1LC1LE_0LD1RD_1LA0LA_1LE0RF_---1RG_0RC1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RE_0RD1LD_1RA0RA_1RE0LF_---1LG_0LC1LE") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1010_01 : ~halts (TM_from_str "1RB1LD_1LC1LE_0LE0RA_1LB0LE_1RF0LC_0RE0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RE_0RE0LA_1RB0RE_1LF0RC_0LE0LG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1010_02 : ~halts (TM_from_str "1RB1LD_1LC1LE_0RA1LC_1LA0LF_0RA1RE_0LC0LG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RE_0LA1RC_1RA0RF_0LA1LE_0RC0RG_---0RA") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1010_03 : ~halts (TM_from_str "1RB1LD_1LC1LE_1RA0LB_0RG1RE_1RB1RF_1LB0RD_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RE_1LA0RB_0LG1LE_1LB1LF_1RB0LD_---1RF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1010_04 : ~halts (TM_from_str "1RB1LD_1LC1LE_1RA0LB_1LB1RE_0RG1RF_0RA0RD_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RE_1LA0RB_1RB1LE_0LG1LF_0LA0LD_---1RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1010_05 : ~halts (TM_from_str "1RB1LD_1LC1LE_1RA1LB_0LE0RA_1RF0LD_0RE0RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RE_1LA1RB_0RE0LA_1LF0RD_0LE0LG_---1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1010_06 : ~halts (TM_from_str "1RB1LD_1LC1LF_1LF0RD_1LA0LE_1LD1LC_---0RG_0RE1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RF_1RF0LD_1RA0RE_1RD1RC_---0LG_0LE1LG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1010_07 : ~halts (TM_from_str "1RB1LD_1LC1LF_1RE0RD_1LA0LE_1LA1LA_0RC1RG_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RF_1LE0LD_1RA0RE_1RA1RA_0LC1LG_---1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1010_08 : ~halts (TM_from_str "1RB1LD_1LC1LG_---0LD_1RE0LE_0RF1LC_1LA1RE_0RA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RG_---0RD_1LE0RE_0LF1RC_1RA1LE_0LA1RG") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1010_09 : ~halts (TM_from_str "1RB1LD_1LC1LG_---1RA_1LF1RE_0RD1RD_0LA1LB_0LE0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RG_---1LA_1RF1LE_0LD1LD_0RA1RB_0RE0RF") (CPS_LRU_FAR 20000 10000 6 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1010_10 : ~halts (TM_from_str "1RB1LD_1LC1LG_0RD1RA_---0LE_1RF0LA_0RC1LB_0LB1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RG_0LD1LA_---0RE_1LF0RA_0LC1RB_0RB1LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_1010_11 : ~halts (TM_from_str "1RB1LD_1LC1LG_0RD1RC_1RE0RA_1RF0LB_1LE---_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RG_0LD1LC_1LE0LA_1LF0RB_1RE---_0RA1RB") (CPS_LRU_FAR 20000 10000 12 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1010_12 : ~halts (TM_from_str "1RB1LD_1LC1LG_0RF1RA_---0LE_1RF0LA_0RC0LE_0LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1RG_0LF1LA_---0RE_1LF0RA_0LC0RE_0RB1RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1010_13 : ~halts (TM_from_str "1RB1LD_1LC1RA_1RE1LD_0LC1LA_0RF0RG_---1RE_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LA_1LE1RD_0RC1RA_0LF0LG_---1LE_0RA0LA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1010_14 : ~halts (TM_from_str "1RB1LD_1LC1RB_---1LD_1RE0LF_0RD1LB_0LD1LG_1LE1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_---1RD_1LE0RF_0LD1RB_0RD1RG_1RE1LA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1010_15 : ~halts (TM_from_str "1RB1LD_1LC1RB_0LE1LA_1RF0LC_1LD1LG_0RB1RF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_0RE1RA_1LF0RC_1RD1RG_0LB1LF_---1RE") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1010_16 : ~halts (TM_from_str "1RB1LD_1LC1RB_0RE1LD_0LE1LG_1RF0LE_0RB---_0LA0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_0LE1RD_0RE1RG_1LF0RE_0LB---_0RA0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1010_17 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_0LG0LC_1RF0LE_1RF0RB_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1RE1RA_0RG0RC_1LF0RE_1LF0LB_1LC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1010_18 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_1RF0LC_0LD0LG_0RA0RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1RE1RA_1LF0RC_0RD0RG_0LA0LA_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1010_19 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_1RF0LC_0LD0LG_1RF0RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1RE1RA_1LF0RC_0RD0RG_1LF0LA_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1010_20 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_1RF0LC_0LF0LE_1RG0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1RE1RA_1LF0RC_0RF0RE_1LG0LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1010_21 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_1RF0LC_0LF0LG_1RF0RA_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1RE1RA_1LF0RC_0RF0RG_1LF0LA_---0RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1010_22 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_1RF0LC_1LD0LG_---0RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1RE1RA_1LF0RC_1RD0RG_---0LA_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1010_23 : ~halts (TM_from_str "1RB1LD_1LC1RB_1LE1LA_1RF0LC_1LF0LG_0RA0RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1RE1RA_1LF0RC_1RF0RG_0LA0LA_---0LB") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_1010_24 : ~halts (TM_from_str "1RB1LD_1LC1RB_1RE1LA_0LG0LC_1LF0RB_1LC0LF_1LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_1LE1RA_0RG0RC_1RF0LB_1RC0RF_1RC---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
