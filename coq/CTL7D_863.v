(* CTL7D_863.v — 25 machine-checked BB(7) CTL/FAR/MitM_CTL proofs (shard 863) *)
From BusyCoq Require Import CTL7_Decider_Base.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_863_00 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LG1LD_1LE0LF_0RE0LF_1LA0LC_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RG1RD_1RE0RF_0LE0RF_1RA0RC_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_863_01 : ~halts (TM_from_str "1RB1LA_1LC0RA_1LG1LD_1LE0LF_1LF0LD_0RB1LE_0LE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1RG1RD_1RE0RF_1RF0RD_0LB1RE_0RE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_863_02 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RA0LD_1LE0LF_1LA0LA_1LG1LE_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LA0RD_1RE0RF_1RA0RA_1RG1RE_---0RC") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_863_03 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RA1LD_1LC0LE_1LG0LF_---1LC_0RF0RB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LA1RD_1RC0RE_1RG0RF_---1RC_0LF0LB") (RWL_mod_FAR 20000 10000 6 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_863_04 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RA1LD_1LE1RD_1LB0LF_1LA0LG_---0LD") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LA1RD_1RE1LD_1RB0RF_1RA0RG_---0RD") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_863_05 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RC0LD_0LE1LF_1RE0RB_0LG1LD_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LC0RD_0RE1RF_1LE0LB_0RG1RD_---0RA") (CPS_LRU_FAR 20000 10000 2 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_863_06 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RC0LD_1LE1RG_0LF0LG_1RC---_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LC0RD_1RE1LG_0RF0RG_1LC---_1LG0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_863_07 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RD0LC_1LE1LG_0RF1LD_1LA0LE_---0LF") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LD0RC_1RE1RG_0LF1RD_1RA0RE_---0RF") (RWL_mod_FAR 20000 10000 6 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_863_08 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RD0LC_1RE0LC_1LG1RF_0RD1RG_---0LA") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LD0RC_1LE0RC_1RG1LF_0LD1LG_---0RA") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD CPS_LRU_FAR mir=True *)
Lemma ctld_863_09 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RD0LD_1LE1RG_0LF0LG_1RC---_1RG0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LD0RD_1RE1LG_0RF0RG_1LC---_1LG0RB") (CPS_LRU_FAR 20000 10000 6 3200 1 6 1 0)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_863_10 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RD1RD_1LE1LD_0LC0LF_1LA0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LD1LD_1RE1RD_0RC0RF_1RA0RG_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_863_11 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RD1RD_1LE1LD_0RA0LF_1LC0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LD1LD_1RE1RD_0LA0RF_1RC0RG_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_863_12 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RD1RD_1LE1LD_1RB0LF_1LC0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LD1LD_1RE1RD_1LB0RF_1RC0RG_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_863_13 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RE1RD_1LE1LD_0LC0LF_1LA0LG_---0LC") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LE1LD_1RE1RD_0RC0RF_1RA0RG_---0RC") (RWL_mod_FAR 20000 10000 1 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_863_14 : ~halts (TM_from_str "1RB1LA_1LC0RA_1RF0LD_0LE1LA_1LB0LC_1RG0RE_1RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LA_1LF0RD_0RE1RA_1RB0RC_1LG0LE_1LC---") (RWL_mod_FAR 20000 10000 4 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_863_15 : ~halts (TM_from_str "1RB1LA_1LC0RB_0LC0LD_1RD0RE_1RF0LB_0LA1RG_1RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LB_0RC0RD_1LD0LE_1LF0RB_0RA1LG_1LE---") (RWL_mod_FAR 20000 10000 2 3200 2 6 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_863_16 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE---_1LF0LG_0RE1LD_1LA1LE") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE---_1RF0RG_0LE1RD_1RA1RE") (RWL_mod_FAR 20000 10000 3 3200 2 4 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_863_17 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE0LG_1LF0LB_1LB1LE_0LF---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE0RG_1RF0RB_1RB1RE_0RF---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_863_18 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE0LG_1LF0LB_1LB1LE_0RC---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE0RG_1RF0RB_1RB1RE_0LC---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_863_19 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE0LG_1LF0LB_1LB1LE_0RE---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE0RG_1RF0RB_1RB1RE_0LE---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_863_20 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE0LG_1LF0LB_1LB1LE_1RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE0RG_1RF0RB_1RB1RE_1LB---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_863_21 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE1LG_1LF0LB_1LB1LE_0LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE1RG_1RF0RB_1RB1RE_0RB---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_863_22 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE1LG_1LF0LB_1LB1LE_0RB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE1RG_1RF0RB_1RB1RE_0LB---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_863_23 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1LE1LG_1LF0LB_1LB1LE_1LB---") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1RE1RG_1RF0RB_1RB1RE_1RB---") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.

(* CTLD RWL_mod_FAR mir=True *)
Lemma ctld_863_24 : ~halts (TM_from_str "1RB1LA_1LC0RC_0RA0LD_1RE1LE_0LF---_1LB1LG_1LF0LB") c0.
Proof. apply (prove_ctl7_dec_mir _ (TM_from_str "1LB1RA_1RC0LC_0LA0RD_1LE1RE_0RF---_1RB1RG_1RF0RB") (RWL_mod_FAR 40000 20000 4 3200 2 2 4 2)). check_mirror_id7_ctld. vm_cast_no_check (eq_refl true). Qed.
