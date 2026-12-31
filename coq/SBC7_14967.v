(* SBC7_14967.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14967) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14967_00 : ~halts (TM_from_str "1RB0RF_0LC0RA_1LD1RC_1RE0LC_---1RA_1LG1RG_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=11000 d1=11001 d1a=- *)
Lemma sbc7_14967_01 : ~halts (TM_from_str "1RB0RF_0LC0RA_1LE0LD_0RB---_1LF0LG_0RG0LB_1RE1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC0LA_1RE0RD_0LB---_1RF0RG_0LG0RB_1LE1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B B D [1] [0] [0;1;0] [0] [1;1;0;0;0] [1;1;0;0;1] [0;1;0;0;1] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14967_02 : ~halts (TM_from_str "1RB0RF_0LC0RA_1LE0RD_1LB---_1RE1RA_0LB1RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14967_03 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RC1RD_0LE0RG_0LC0RF_1LD1RC_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14967_04 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RC1RD_0LE1RG_0LC0RF_1LD1RC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14967_05 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RD0LD_0RE1LB_0LF1RC_0RG---_1LB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14967_06 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RD0LD_0RE1LB_1LB0LF_0RG---_1LF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14967_07 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RD0LD_0RE1LB_1LB1RC_0LG---_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14967_08 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RD0LD_0RE1LB_1LB1RC_0LG---_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14967_09 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RF0LD_0RE1RD_1LB---_0RG0RG_1LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14967_10 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RF0RD_0LE---_0LF1LB_0RG1RD_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14967_11 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RF0RD_0LE---_1RD0LF_0RG1LB_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14967_12 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RF1RD_0LE---_0LF0RD_0RG1LB_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14967_13 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RF1RD_0LE---_1LB0LF_0RG0RD_1LB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_14967_14 : ~halts (TM_from_str "1RB0RF_0LC0RA_1RG1RD_1LE1RB_1RF0LD_0LA1RC_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D D A [0] [1] [1;1;1] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.
