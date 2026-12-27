(* CTL7D_5550.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 5550) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5550_00 : ~halts (TM_from_str "1RB1LC_0RC0RD_1LD1RE_1LC0RG_1LF0RE_0LF1RA_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC0LD_1RD1LE_1RC0LG_1RF0LE_0RF1LA_---0LB") (CPS_LRU_FAR 20000 10000 12 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5550_01 : ~halts (TM_from_str "1RB1LC_0RC1RD_0RD0LE_1LA0RC_1RF0LG_0RE---_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_0LC1LD_0LD0RE_1RA0LC_1LF0RG_0LE---_0RA1RB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5550_02 : ~halts (TM_from_str "1RB1LC_1LA0LG_1LD0LF_0RE1RD_1LB0RD_0LB0LA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0RG_1RD0RF_0LE1LD_1RB0LD_0RB0RA_---1LD") (RWL_mod_FAR 40000 20000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5550_03 : ~halts (TM_from_str "1RB1LC_1LA0RD_0LB0RF_1RE---_0LA0RF_0RG1LG_0LC1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_0RB0LF_1LE---_0RA0LF_0LG1RG_0RC1LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5550_04 : ~halts (TM_from_str "1RB1LC_1LA0RD_0RB1LF_1RB0LE_1RD---_1LG0LA_0LE1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LD_0LB1RF_1LB0RE_1LD---_1RG0RA_0RE1LC") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5550_05 : ~halts (TM_from_str "1RB1LC_1LA0RE_1LD0LD_1RE1LE_0LA1RF_0RG0RB_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA0LE_1RD0RD_1LE1RE_0RA1LF_0LG0LB_---1LF") (RWL_mod_FAR 40000 20000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5550_06 : ~halts (TM_from_str "1RB1LC_1LA1LF_1RD0LC_0RE1RD_1LB0LE_0RG1LG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RF_1LD0RC_0LE1LD_1RB0RE_0LG1RG_---0LD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5550_07 : ~halts (TM_from_str "1RB1LC_1LA1RG_1RD0LE_1RB1RC_1LB1LF_1LF1LA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1LG_1LD0RE_1LB1LC_1RB1RF_1RF1RA_---0LD") (RWL_mod_FAR 20000 10000 1 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5550_08 : ~halts (TM_from_str "1RB1LC_1LB0LC_1LD0LA_1LE1LF_1RF0RE_0LG1RE_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RB0RC_1RD0RA_1RE1RF_1LF0LE_0RG1LE_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5550_09 : ~halts (TM_from_str "1RB1LC_1LC0RE_1LF1LD_0RB0LA_1LA1RE_0LG---_0RE0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC0LE_1RF1RD_0LB0RA_1RA1LE_0RG---_0LE0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5550_10 : ~halts (TM_from_str "1RB1LC_1LC1RB_0LG1LD_0LE0LF_0RF---_0RG1LA_1RF0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RC1LB_0RG1RD_0RE0RF_0LF---_0LG1RA_1LF0LF") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5550_11 : ~halts (TM_from_str "1RB1LD_0LC1RF_1RA1LC_1RB1LE_0RB0LG_1RE0LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0RC1LF_1LA1RC_1LB1RE_0LB0RG_1LE0RD_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5550_12 : ~halts (TM_from_str "1RB1LD_0RC0LF_0RD1RC_1LE1LB_1LF---_1LA1LG_1RA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0RF_0LD1LC_1RE1RB_1RF---_1RA1RG_1LA0RB") (RWL_mod_FAR 40000 20000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5550_13 : ~halts (TM_from_str "1RB1LD_0RC0RE_1LC0LA_1RE1LD_---0RF_0RB0LG_1LG0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LE_1RC0RA_1LE1RD_---0LF_0LB0RG_1RG0LD") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5550_14 : ~halts (TM_from_str "1RB1LD_0RC0RG_0RD0RB_1RE1LF_1LF---_0LF1RA_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC0LG_0LD0LB_1LE1RF_1RF---_0RF1LA_1RG0LC") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5550_15 : ~halts (TM_from_str "1RB1LD_0RC1RE_1LC1RA_0LE1LE_0RF1LF_0RG0LA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_0LC1LE_1RC1LA_0RE1RE_0LF1RF_0LG0RA_---1LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5550_16 : ~halts (TM_from_str "1RB1LD_1LC0RG_1RD0LC_1LE0RF_0LA1LC_---1RA_0RD1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC0LG_1LD0RC_1RE0LF_0RA1RC_---1LA_0LD1RA") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5550_17 : ~halts (TM_from_str "1RB1LD_1LC1RB_0RE1LA_1LB0LC_1LF0RF_0RC0RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LB_0LE1RA_1RB0RC_1RF0LF_0LC0LG_---1LE") (RWL_mod_FAR 20000 10000 6 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5550_18 : ~halts (TM_from_str "1RB1LD_1LC1RD_1LA1LA_1LE0RB_0RF0LD_---1RG_1RC1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1RC1LD_1RA1RA_1RE0LB_0LF0RD_---1LG_1LC1LF") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5550_19 : ~halts (TM_from_str "1RB1LD_1RC0LE_1RD0RF_1LA0LB_1LF0RA_1LG0LB_1LD---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0RE_1LD0LF_1RA0RB_1RF0LA_1RG0RB_1RD---") (RWL_mod_FAR 20000 10000 3 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5550_20 : ~halts (TM_from_str "1RB1LD_1RC0RA_0LA0LE_0RB0LE_1LF0LD_1LA1LG_0LC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LA_0RA0RE_0LB0RE_1RF0RD_1RA1RG_0RC---") (RWL_mod_FAR 20000 10000 2 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5550_21 : ~halts (TM_from_str "1RB1LD_1RC0RF_1RD---_1LA0LE_0LE1RA_0RB0RG_1LG0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LF_1LD---_1RA0RE_0RE1LA_0LB0LG_1RG0LB") (RWL_mod_FAR 20000 10000 3 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_5550_22 : ~halts (TM_from_str "1RB1LD_1RC0RG_1LA0LC_0RD0LE_0RF---_1LC1RF_1LE0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RD_1LC0LG_1RA0RC_0LD0RE_0LF---_1RC1LF_1RE0LB") (CPS_LRU_FAR 20000 10000 4 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5550_23 : ~halts (TM_from_str "1RB1LE_0LB0RC_1RD---_0LA1RA_1LF0LA_0RD0LG_0RF0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RB0LC_1LD---_0RA1LA_1RF0RA_0LD0RG_0LF0RE") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_5550_24 : ~halts (TM_from_str "1RB1LE_0LC0RA_---1LD_1LE1RG_1LF0LB_0RG0LE_1RA0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RE_0RC0LA_---1RD_1RE1LG_1RF0RB_0LG0RE_1LA0LD") (RWL_mod_FAR 20000 10000 2 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
