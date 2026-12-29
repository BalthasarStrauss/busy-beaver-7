(* CTL7D_175.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 175) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_175_00 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_---1RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_175_01 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_175_02 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_---1LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_175_03 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_---1LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_175_04 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_---1LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_175_05 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_---1LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_175_06 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RC---_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LC---_---1LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_175_07 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RF0RC_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LF0LC_---0RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_175_08 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RF0RC_---0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LF0LC_---0RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_175_09 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RF0RC_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LF0LC_---0RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_175_10 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RF0RC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LF0LC_---0RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_175_11 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RF0RC_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LF0LC_---0RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_175_12 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RF0RC_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LF0LC_---0RF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_175_13 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RF0RC_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LF0LC_---0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_175_14 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RF0RC_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LF0LC_---0LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_175_15 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RF0RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LF0LC_---0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_175_16 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RF0RC_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LF0LC_---0LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_175_17 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RF0RC_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LF0LC_---0LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_175_18 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RF0RC_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LF0LC_---0LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_175_19 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RF0RC_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LF0LC_---1RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_175_20 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RF0RC_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LF0LC_---1RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_175_21 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RF0RC_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LF0LC_---1RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_175_22 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RF0RC_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LF0LC_---1RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_175_23 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RF0RC_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LF0LC_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_175_24 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1RG0LE_1RF0LA_1RF0RC_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1LG0RE_1LF0RA_1LF0LC_---1RF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
