(* CTL7D_082.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 82) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_082_00 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1LA0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1RA0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_082_01 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1LA0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1RA0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_082_02 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1LA1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1RA1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_082_03 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1LA1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1RA1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_082_04 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1LB0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1RB0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_082_05 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1LB0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1RB0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_082_06 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1LB0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1RB0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_082_07 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1LB1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1RB1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_082_08 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1LB1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1RB1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_082_09 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1LC0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1RC0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_082_10 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1LC0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1RC0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_082_11 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1LC0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1RC0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_082_12 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1LC1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1RC1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_082_13 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1LC1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1RC1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_082_14 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1LD0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1RD0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_082_15 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1LD1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1RD1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_082_16 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1LE0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1RE0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_082_17 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1LF0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1RF0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_082_18 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1LF0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1RF0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_082_19 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1LF0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1RF0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_082_20 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1LF1LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1RF1RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_082_21 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1LF1RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1RF1LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_082_22 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1LG0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1RG0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_082_23 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1LG0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1RG0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_082_24 : ~halts (TM_from_str "1RB1RC_1LA1RF_0LG0RD_1LE0RB_1LF---_1RA0LF_1LG0RG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_0RG0LD_1RE0LB_1RF---_1LA0RF_1RG0LG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
