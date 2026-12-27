(* CTL7D_5076.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5076) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5076_00 : ~halts (TM_from_str "1RB1LD_1LC0RE_---1LD_0LE1LG_0RA0LF_1RA0LB_1RB0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LE_---1RD_0RE1RG_0LA0RF_1LA0RB_1LB0RA") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5076_01 : ~halts (TM_from_str "1RB1LD_1LC0RF_1LD0LB_1RE0RB_0LG0RA_1LB1RE_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LF_1RD0RB_1LE0LB_0RG0LA_1RB1LE_---1RE") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5076_02 : ~halts (TM_from_str "1RB1LD_1LC1RF_0RD0LC_1LE1RG_1LF1LG_1LA1RB_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LF_0LD0RC_1RE1LG_1RF1RG_1RA1LB_---0LB") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5076_03 : ~halts (TM_from_str "1RB1LD_1LC1RG_1LD0RA_1RE1LG_---1RF_1LA1RC_0LA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_1RD0LA_1LE1RG_---1LF_1RA1LC_0RA0LD") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5076_04 : ~halts (TM_from_str "1RB1LD_1LC1RG_1RE0LD_1LE0LC_1RE1RF_1RA1LA_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LG_1LE0RD_1RE0RC_1LE1LF_1LA1RA_---0RF") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5076_05 : ~halts (TM_from_str "1RB1LD_1RC0LF_1LA0RE_0RB0LA_0LD1LA_1LG1RB_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RF_1RA0LE_0LB0RA_0RD1RA_1RG1LB_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5076_06 : ~halts (TM_from_str "1RB1LD_1RC0RE_0LC0RD_1LA0RG_1LF0RF_0LA0LB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_0RC0LD_1RA0LG_1RF0LF_0RA0RB_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5076_07 : ~halts (TM_from_str "1RB1LD_1RC0RE_0LC0RD_1LA0RG_1LF0RF_0LA1LA_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_0RC0LD_1RA0LG_1RF0LF_0RA1RA_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5076_08 : ~halts (TM_from_str "1RB1LD_1RC0RE_0LC0RD_1LA0RG_1LF1RB_0LF1LD_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_0RC0LD_1RA0LG_1RF1LB_0RF1RD_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5076_09 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LA_1LC0RA_0LF0RF_0LG1RB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RA_1RC0LA_0RF0LF_0RG1LB_---0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5076_10 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LA_1LC1LC_0LG0RF_---1RB_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RA_1RC1RC_0RG0LF_---1LB_1LE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5076_11 : ~halts (TM_from_str "1RB1LD_1RC0RE_1LA0LA_1RA1LC_0LG0RF_---1RB_1RE0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LE_1RA0RA_1LA1RC_0RG0LF_---1LB_1LE0RB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5076_12 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0LA_1LC0RE_0LB1LD_0LE0RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0RA_1RC0LE_0RB1RD_0RE0LG_---1LB") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5076_13 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RD_1RB0LE_1RA0LD_1RG1RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0LD_1LB0RE_1LA0RD_1LG1LE_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5076_14 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RD_1RB0LE_1RD0LD_0RG1RE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0LD_1LB0RE_1LD0RD_0LG1LE_1LB---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5076_15 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RD_1RB0LE_1RD0LD_1RG1RE_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0LD_1LB0RE_1LD0RD_1LG1LE_0RC---") (RWL_mod_FAR 20000 10000 4 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5076_16 : ~halts (TM_from_str "1RB1LD_1RC0RF_1LA0RD_1RB0LE_1RD0LD_1RG1RE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1RA0LD_1LB0RE_1LD0RD_1LG1LE_0LB---") (RWL_mod_FAR 20000 10000 8 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5076_17 : ~halts (TM_from_str "1RB1LD_1RC1LE_1LA0RB_0RF0LA_0RD0RB_1LG0LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1RE_1RA0LB_0LF0RA_0LD0LB_1RG0RF_---0RC") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5076_18 : ~halts (TM_from_str "1RB1LD_1RC1RA_0LA0RB_1LF0LE_1LB0LF_0LG0LE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LA_0RA0LB_1RF0RE_1RB0RF_0RG0RE_---0RA") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5076_19 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LA0RF_---1LE_1LC1LA_0RE0LE_1LD1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_0RA0LF_---1RE_1RC1RA_0LE0RE_1RD1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5076_20 : ~halts (TM_from_str "1RB1LD_1RC1RG_0LA0RF_---1LE_1LC1LA_0RE0LE_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_0RA0LF_---1RE_1RC1RA_0LE0RE_1LC1LF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5076_21 : ~halts (TM_from_str "1RB1LD_1RC1RG_1RD1LF_1LE0LE_0LA1RE_---1RB_0RF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC1LG_1LD1RF_1RE0RE_0RA1LE_---1LB_0LF0LG") (RWL_mod_FAR 20000 10000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5076_22 : ~halts (TM_from_str "1RB1LE_0LC---_1LD1LC_0RA1RG_0RF1RF_0RG1RE_1RD0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC---_1RD1RC_0LA1LG_0LF1LF_0LG1LE_1LD0RC") (RWL_mod_FAR 40000 20000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5076_23 : ~halts (TM_from_str "1RB1LE_0LC---_1RG0RD_1RE1RA_1RF0LE_1RC0LF_1LA1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC---_1LG0LD_1LE1LA_1LF0RE_1LC0RF_1RA1LF") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5076_24 : ~halts (TM_from_str "1RB1LE_0LC0RF_1LD1LC_1RA0LA_0LF0LD_0RG0RA_1RF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LF_1RD1RC_1LA0RA_0RF0RD_0LG0LA_1LF---") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
