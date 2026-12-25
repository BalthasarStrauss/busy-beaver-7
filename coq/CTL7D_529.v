(* CTL7D_529.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 529) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_529_00 : ~halts (TM_from_str "1RB0RB_1LC1LG_0LA1RD_0RB1LE_---0LF_1RG0LD_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1RG_0RA1LD_0LB1RE_---0RF_1LG0RD_0LC---") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_529_01 : ~halts (TM_from_str "1RB0RB_1LC1RA_0RG0LD_1LE1LF_0RB0LB_1LD0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_0LG0RD_1RE1RF_0LB0RB_1RD0RG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_529_02 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_0LE0LD_0LF0LG_1RF1LB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_0RE0RD_0RF0RG_1LF1RB_---0RB") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_529_03 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_0LE0LD_0RF1LG_1RF0RB_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_0RE0RD_0LF1RG_1LF0LB_---1LB") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_529_04 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0LC_0LE0LD_0RF1LG_1RF1LB_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0RC_0RE0RD_0LF1RG_1LF1RB_---0RB") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_529_05 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LD0RA_1LE0LD_1RB1LF_0LG0RD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1RD0LA_1RE0RD_1LB1RF_0RG0LD_---0RA") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_529_06 : ~halts (TM_from_str "1RB0RB_1LC1RA_1LE0LD_1LC1LF_1RA0LC_1LD1LG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1RE0RD_1RC1RF_1LA0RC_1RD1RG_---1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_529_07 : ~halts (TM_from_str "1RB0RB_1LC1RA_1RD0LC_1LE1LG_1RF0LD_---0RA_0LC0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1LD0RC_1RE1RG_1LF0RD_---0LA_0RC0RF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_529_08 : ~halts (TM_from_str "1RB0RB_1LC1RA_1RF0LD_1LE0LC_1LB---_1LG1LB_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LA_1LF0RD_1RE0RC_1RB---_1RG1RB_0RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_529_09 : ~halts (TM_from_str "1RB0RB_1LC1RB_---0LD_1RE1LD_0RF0RG_1RA0LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_---0RD_1LE1RD_0LF0LG_1LA0RG_0RF1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_529_10 : ~halts (TM_from_str "1RB0RB_1LC1RB_---0LD_1RE1LD_0RF1RA_1RA0LG_0LF1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_---0RD_1LE1RD_0LF1LA_1LA0RG_0RF1RF") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_529_11 : ~halts (TM_from_str "1RB0RB_1LC1RB_---1LD_1RE1LF_1RA0LE_1RA0LG_0LC1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_---1RD_1LE1RF_1LA0RE_1LA0RG_0RC1RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_529_12 : ~halts (TM_from_str "1RB0RB_1LC1RB_0LA1LD_1LE0LG_0RF0LC_1LA1RF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_0RA1RD_1RE0RG_0LF0RC_1RA1LF_---1LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_529_13 : ~halts (TM_from_str "1RB0RB_1LC1RB_0LA1LD_1LE0RC_1RF1LG_1LA1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_0RA1RD_1RE0LC_1LF1RG_1RA1LF_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_529_14 : ~halts (TM_from_str "1RB0RB_1LC1RB_0LA1LD_1LE1LE_1RF1LG_1LA1RF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_0RA1RD_1RE1RE_1LF1RG_1RA1LF_---0RC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_529_15 : ~halts (TM_from_str "1RB0RB_1LC1RB_1LD1RA_0LA1LE_0LF0LG_1LD1LE_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_1RD1LA_0RA1RE_0RF0RG_1RD1RE_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_529_16 : ~halts (TM_from_str "1RB0RB_1LC1RB_1LD1RA_0LF1LE_0LD0LG_0RA0RB_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_1RD1LA_0RF1RE_0RD0RG_0LA0LB_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_529_17 : ~halts (TM_from_str "1RB0RB_1LC1RB_1LD1RA_1RB1LE_0LF0LG_1LA1LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_1RD1LA_1LB1RE_0RF0RG_1RA1RF_---0RD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_529_18 : ~halts (TM_from_str "1RB0RB_1LC1RB_1LG1LD_1RE0LF_1RA0LD_0RE1LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_1RG1RD_1LE0RF_1LA0RD_0LE1RF_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_529_19 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RA1LD_0LE1LF_1LC0LE_0LG0LC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_1LA1RD_0RE1RF_1RC0RE_0RG0RC_---0RA") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_529_20 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RA1LD_0LE1LG_0RF0LE_0LB---_1LE0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_1LA1RD_0RE1RG_0LF0RE_0RB---_1RE0RC") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_529_21 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RA1RD_---1RE_1RF0RC_1LG1LF_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_1LA1LD_---1LE_1LF0LC_1RG1RF_0RB0RG") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_529_22 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RC0LD_1LE1RG_1RF0LG_---1RA_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_1LC0RD_1RE1LG_1LF0RG_---1LA_1RF0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_529_23 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RD0LD_1LE0RB_1RF0LG_---1RA_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_1LD0RD_1RE0LB_1LF0RG_---1LA_1RF0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_529_24 : ~halts (TM_from_str "1RB0RB_1LC1RB_1RD0LD_1LE1RG_1RF0LG_---1RA_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB0LB_1RC1LB_1LD0RD_1RE1LG_1LF0RG_---1LA_1RF0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
