(* CTL7D_058.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 58) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_058_00 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LF0LE_1RF0LA_1RC1RG_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RF0RE_1LF0RA_1LC1LG_---0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_058_01 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LF0LE_1RF0LA_1RC1RG_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RF0RE_1LF0RA_1LC1LG_---0LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_058_02 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LF0LE_1RF0LA_1RC1RG_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RF0RE_1LF0RA_1LC1LG_---0LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_058_03 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LF0LE_1RF0LA_1RC1RG_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RF0RE_1LF0RA_1LC1LG_---1RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_058_04 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LF0LE_1RF0LA_1RC1RG_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RF0RE_1LF0RA_1LC1LG_---1RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_058_05 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LF0LE_1RF0LA_1RC1RG_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RF0RE_1LF0RA_1LC1LG_---1RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_058_06 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LF0LE_1RF0LA_1RC1RG_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RF0RE_1LF0RA_1LC1LG_---1RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_058_07 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LF0LE_1RF0LA_1RC1RG_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RF0RE_1LF0RA_1LC1LG_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_058_08 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LF0LE_1RF0LA_1RC1RG_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RF0RE_1LF0RA_1LC1LG_---1RF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_058_09 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LF0LE_1RF0LA_1RC1RG_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RF0RE_1LF0RA_1LC1LG_---1LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_058_10 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LF0LE_1RF0LA_1RC1RG_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RF0RE_1LF0RA_1LC1LG_---1LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_058_11 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LF0LE_1RF0LA_1RC1RG_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RF0RE_1LF0RA_1LC1LG_---1LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_058_12 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LF0LE_1RF0LA_1RC1RG_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RF0RE_1LF0RA_1LC1LG_---1LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_058_13 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LF0LE_1RF0LA_1RC1RG_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RF0RE_1LF0RA_1LC1LG_---1LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_058_14 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC---_0LA0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RG0RE_1LF0RA_1LC---_0RA0RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_058_15 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC---_0LA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RG0RE_1LF0RA_1LC---_0RA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_058_16 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC---_0LA0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RG0RE_1LF0RA_1LC---_0RA0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_058_17 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC---_0LA0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RG0RE_1LF0RA_1LC---_0RA0LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_058_18 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC---_0LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RG0RE_1LF0RA_1LC---_0RA0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_058_19 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC---_0LA1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RG0RE_1LF0RA_1LC---_0RA1RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_058_20 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC---_0LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RG0RE_1LF0RA_1LC---_0RA1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_058_21 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC---_0LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RG0RE_1LF0RA_1LC---_0RA1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_058_22 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC---_0LB0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RG0RE_1LF0RA_1LC---_0RB0RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_058_23 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC---_0LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RG0RE_1LF0RA_1LC---_0RB0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_058_24 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LG0LE_1RF0LA_1RC---_0LB0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RG0RE_1LF0RA_1LC---_0RB0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
