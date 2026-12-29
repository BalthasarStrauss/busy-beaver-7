(* CTL7D_263.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 263) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_263_00 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_---0RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_263_01 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_---0RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_263_02 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_---0RF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_263_03 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_---0RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_---0LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_263_04 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_---0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_---0LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_263_05 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_---0RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_---0LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_263_06 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_---0RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_---0LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_263_07 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_---0RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_---0LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_263_08 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_---1LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_---1RA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_263_09 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_---1LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_---1RB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_263_10 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_---1LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_---1RC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_263_11 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_---1LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_---1RD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_263_12 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_---1LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_---1RF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_263_13 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_---1RA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_---1LA") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_263_14 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_---1RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_---1LB") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_263_15 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_---1RC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_---1LC") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_263_16 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_---1RD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_---1LD") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_263_17 : ~halts (TM_from_str "1RB1RC_1LA1RF_1LG0RD_1LE0RB_1LF---_1RA0LF_---1RF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LF_1RG0LD_1RE0LB_1RF---_1LA0RF_---1LF") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_263_18 : ~halts (TM_from_str "1RB1RC_1LA1RG_0LE0RD_1LE0RB_1LF0LA_---0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_0RE0LD_1RE0LB_1RF0RA_---0RG_1LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_263_19 : ~halts (TM_from_str "1RB1RC_1LA1RG_0LE0RD_1LE0RB_1LF0LB_---0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_0RE0LD_1RE0LB_1RF0RB_---0RG_1LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_263_20 : ~halts (TM_from_str "1RB1RC_1LA1RG_0LE0RD_1LE0RB_1LF0LC_---0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_0RE0LD_1RE0LB_1RF0RC_---0RG_1LA0RG") (CPS_LRU_FAR 20000 10000 2 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_263_21 : ~halts (TM_from_str "1RB1RC_1LA1RG_0LE0RD_1LE0RB_1LF0LD_---0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_0RE0LD_1RE0LB_1RF0RD_---0RG_1LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_263_22 : ~halts (TM_from_str "1RB1RC_1LA1RG_0LE0RD_1LE0RB_1LF0LF_---0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_0RE0LD_1RE0LB_1RF0RF_---0RG_1LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_263_23 : ~halts (TM_from_str "1RB1RC_1LA1RG_0LE0RD_1LE0RB_1LF0LG_---0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_0RE0LD_1RE0LB_1RF0RG_---0RG_1LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_263_24 : ~halts (TM_from_str "1RB1RC_1LA1RG_0LE0RD_1LE0RB_1LF0RA_---0LG_1RA0LG") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1LC_1RA1LG_0RE0LD_1RE0LB_1RF0LA_---0RG_1LA0RG") (CPS_LRU_FAR 20000 10000 1 3200 1 2 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
