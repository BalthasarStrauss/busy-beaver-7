(* CTL7D_104.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 104) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_104_00 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF1LA_1RA0LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF1RA_1LA0RF_---0LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_104_01 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF1LA_1RA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF1RA_1LA0RF_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_104_02 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF1LA_1RA0LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF1RA_1LA0RF_---1LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_104_03 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF1LB_1RA0LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF1RB_1LA0RF_---0RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_104_04 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF1LB_1RA0LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF1RB_1LA0RF_---0LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_104_05 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF1LB_1RA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF1RB_1LA0RF_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_104_06 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF1LB_1RA0LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF1RB_1LA0RF_---1LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_104_07 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF1LC_1RA0LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF1RC_1LA0RF_---0RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_104_08 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF1LC_1RA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF1RC_1LA0RF_---1RE") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_104_09 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF1LC_1RA0LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF1RC_1LA0RF_---1LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_104_10 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF1LD_1RA0LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF1RD_1LA0RF_---0RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_104_11 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF1LD_1RA0LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF1RD_1LA0RF_---0LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_104_12 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF1LD_1RA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF1RD_1LA0RF_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_104_13 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF1LD_1RA0LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF1RD_1LA0RF_---1LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_104_14 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF1LE_1RA0LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF1RE_1LA0RF_---0RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_104_15 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF1LE_1RA0LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF1RE_1LA0RF_---0LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_104_16 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF1LE_1RA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF1RE_1LA0RF_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_104_17 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF1LE_1RA0LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF1RE_1LA0RF_---1LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_104_18 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF1LF_1RA0LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF1RF_1LA0RF_---0RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_104_19 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF1LF_1RA0LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF1RF_1LA0RF_---0LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_104_20 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF1LF_1RA0LF_---1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF1RF_1LA0RF_---1RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_104_21 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF1LF_1RA0LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF1RF_1LA0RF_---1LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_104_22 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF1LG_1RA0LF_---1RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF1RG_1LA0RF_---1LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_104_23 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF1RA_1RA0LF_---0LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF1LA_1LA0RF_---0RE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_104_24 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF1RA_1RA0LF_---0RE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF1LA_1LA0RF_---0LE") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
