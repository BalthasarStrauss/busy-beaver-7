(* CTL7D_172.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 172) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_172_00 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RF1RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LF1LA_---0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_172_01 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RF1RA_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LF1LA_---0LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_172_02 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RF1RA_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LF1LA_---0LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_172_03 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RF1RA_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LF1LA_---0LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_172_04 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RF1RA_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LF1LA_---1RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_172_05 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RF1RA_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LF1LA_---1RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_172_06 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RF1RA_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LF1LA_---1RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_172_07 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RF1RA_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LF1LA_---1RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_172_08 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RF1RA_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LF1LA_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_172_09 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RF1RA_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LF1LA_---1RF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_172_10 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RF1RA_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LF1LA_---1LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_172_11 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RF1RA_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LF1LA_---1LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_172_12 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RF1RA_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LF1LA_---1LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_172_13 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RF1RA_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LF1LA_---1LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_172_14 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RF1RA_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LF1LA_---1LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_172_15 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_0RG0LE_1RF0LA_1RF1RA_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_0LG0RE_1LF0RA_1LF1LA_---1LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_172_16 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LF0LE_1RF0LA_1RG0LA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RF0RE_1LF0RA_1LG0RA_---0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_172_17 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LF0LE_1RF0LA_1RG0LB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RF0RE_1LF0RA_1LG0RB_---0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_172_18 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LF0LE_1RF0LA_1RG0LC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RF0RE_1LF0RA_1LG0RC_---0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_172_19 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LF0LE_1RF0LA_1RG0LE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RF0RE_1LF0RA_1LG0RE_---0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_172_20 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LF0LE_1RF0LA_1RG0RA_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RF0RE_1LF0RA_1LG0LA_---0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_172_21 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LF0LE_1RF0LA_1RG0RB_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RF0RE_1LF0RA_1LG0LB_---0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_172_22 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LF0LE_1RF0LA_1RG0RC_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RF0RE_1LF0RA_1LG0LC_---0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_172_23 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LF0LE_1RF0LA_1RG0RD_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RF0RE_1LF0RA_1LG0LD_---0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_172_24 : ~halts (TM_from_str "1RB1LC_1LA1LD_1LB0RC_1LF0LE_1RF0LA_1RG0RE_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RC_1RA1RD_1RB0LC_1RF0RE_1LF0RA_1LG0LE_---0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
