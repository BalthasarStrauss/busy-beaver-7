(* SBC7_17902.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17902) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17902_00 : ~halts (TM_from_str "1RB0RC_1LC1LA_0LE1LD_0RA---_1RF1LG_0RB0LC_0LF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RA_0RE1RD_0LA---_1LF1RG_0LB0RC_0RF1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1000 d1a=- *)
Lemma sbc7_17902_01 : ~halts (TM_from_str "1RB0RC_1LC1LA_0RG1LD_0LE0LF_0RF0LB_1RC---_1RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RA_0LG1RD_0RE0RF_0LF0RB_1LC---_1LD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [0] [0] [1;0] [0] [1;1;0;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_17902_02 : ~halts (TM_from_str "1RB0RC_1LC1LB_1RE0LD_1LB1LF_0LG0RA_1LC---_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RB_1LE0RD_1RB1RF_0RG0LA_1RC---_1LA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17902_03 : ~halts (TM_from_str "1RB0RC_1LC1LD_0RD0RD_0LG1RE_1LF0RA_1LB0LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RD_0LD0LD_0RG1LE_1RF0LA_1RB0RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17902_04 : ~halts (TM_from_str "1RB0RC_1LC1LD_0RD0RD_0LG1RE_1LF0RA_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RD_0LD0LD_0RG1LE_1RF0LA_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E G D [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1000 d1a=- *)
Lemma sbc7_17902_05 : ~halts (TM_from_str "1RB0RC_1LC1LE_0LD0LC_1RE1LB_0RF---_1RG0RA_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RE_0RD0RC_1LE1RB_0LF---_1LG0LA_0LA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [1;0;0;1] [1;0;0;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17902_06 : ~halts (TM_from_str "1RB0RC_1LC1LE_0RD0LC_1RA0LF_1LD1LE_0LE0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RE_0LD0RC_1LA0RF_1RD1RE_0RE0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17902_07 : ~halts (TM_from_str "1RB0RC_1LC1LE_0RD0LC_1RA0LF_1LD1LE_0LE0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RE_0LD0RC_1LA0RF_1RD1RE_0RE0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_17902_08 : ~halts (TM_from_str "1RB0RC_1LC1LF_---1LD_1LE0RC_1LA0LB_1RG1RE_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RF_---1RD_1RE0LC_1RA0RB_1LG1LE_1LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E B [1] [1] [0;1;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_17902_09 : ~halts (TM_from_str "1RB0RC_1LC1LF_---1LD_1LE1LE_1LA0LB_1RG1RE_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RF_---1RD_1RE1RE_1RA0RB_1LG1LE_1LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E B [1] [1] [0;1;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_17902_10 : ~halts (TM_from_str "1RB0RC_1LC1LF_---1LD_1RC1LE_1LA0LB_1RG1RE_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RF_---1RD_1LC1RE_1RA0RB_1LG1LE_1LA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E B [1] [1] [0;1;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17902_11 : ~halts (TM_from_str "1RB0RC_1LC1LF_0RE1LD_1RA0LB_1LE1LD_0LG0RD_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RF_0LE1RD_1LA0RB_1RE1RD_0RG0LD_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17902_12 : ~halts (TM_from_str "1RB0RC_1LC1LF_0RE1LD_1RA0LB_1LE1LD_1LG0RD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RF_0LE1RD_1LA0RB_1RE1RD_1RG0LD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_17902_13 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RA1LD_0LE0LB_0LB0RC_0RA0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RF_1LA1RD_0RE0RB_0RB0LC_0LA0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_17902_14 : ~halts (TM_from_str "1RB0RC_1LC1LF_1RA1LD_0LE0LB_0LB0RC_0RE0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_1RC1RF_1LA1RD_0RE0RB_0RB0LC_0LE0RG_---0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1;1] 15000%N. Qed.
