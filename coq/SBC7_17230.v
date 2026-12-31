(* SBC7_17230.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17230) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17230_00 : ~halts (TM_from_str "1RB1RG_0LB0RC_1RD1LD_0LE0RF_1LC0LE_1RA0RG_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB0LC_1LD1RD_0RE0LF_1RC0RE_1LA0LG_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_17230_01 : ~halts (TM_from_str "1RB1RG_0LB0RC_1RD1LG_0LE0RF_1LC0LE_1RA---_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB0LC_1LD1RG_0RE0LF_1RC0RE_1LA---_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17230_02 : ~halts (TM_from_str "1RB1RG_0LB1LC_1LD0LD_0RE0RB_---1LF_1RA1RA_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17230_03 : ~halts (TM_from_str "1RB1RG_0LB1LC_1LD0LD_1RE0RB_---1LF_1RA1RA_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17230_04 : ~halts (TM_from_str "1RB1RG_0LB1LC_1LD1RE_0RE0RB_---1LF_1RA0LD_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17230_05 : ~halts (TM_from_str "1RB1RG_0LB1LC_1RD0LD_0LB1LE_---1LF_1RA0RB_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17230_06 : ~halts (TM_from_str "1RB1RG_0LB1LC_1RD0LE_0LA0RE_1RF0LD_0RG---_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB1RC_1LD0RE_0RA0LE_1LF0RD_0LG---_1RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G A E [0] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_17230_07 : ~halts (TM_from_str "1RB1RG_0LB1LC_1RD0LF_---0RE_1RA0LA_0LA0RC_1LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB1RC_1LD0RF_---0LE_1LA0RA_0RA0LC_1RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_17230_08 : ~halts (TM_from_str "1RB1RG_0LB1LC_1RD0LF_---0RE_1RA1LF_0LA0RC_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RB1RC_1LD0RF_---0LE_1LA1RF_0RA0LC_1RD0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17230_09 : ~halts (TM_from_str "1RB1RG_0LB1LC_1RD0LF_0RF1LE_---1LF_1RA0RB_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17230_10 : ~halts (TM_from_str "1RB1RG_0LB1RC_0LD---_0LB1LE_1LF0LC_1RA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17230_11 : ~halts (TM_from_str "1RB1RG_0LB1RC_0LD---_0LD1LE_1LF0LC_1RA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17230_12 : ~halts (TM_from_str "1RB1RG_0LB1RC_0LD---_0RB1LE_1LF0LC_1RA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17230_13 : ~halts (TM_from_str "1RB1RG_0LB1RC_0LD---_1LA1LE_1LF0LB_1RA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17230_14 : ~halts (TM_from_str "1RB1RG_0LB1RC_0LD---_1LB1LE_1LF0LB_1RA0RD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
