(* SBC7_13720.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13720) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13720_00 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RE1LD_1LE1LC_1LA0RA_---0RG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0LE1RD_1RE1RC_1RA0LA_---0LG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13720_01 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RE1RA_1LA1RC_0RB0LD_1RG---_1LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13720_02 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RE1RA_1LA1RC_0RB0LD_1RG---_1LE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13720_03 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RE1RA_1LA1RC_0RB0LD_1RG---_1LE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13720_04 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RE1RD_1LA1RC_0RB0LD_1RG---_0LC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13720_05 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RE1RD_1LA1RC_0RB0LD_1RG---_1LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13720_06 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RE1RD_1LA1RC_0RB0LD_1RG---_1LE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13720_07 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RE1RD_1LA1RC_0RB0LD_1RG---_1LE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13720_08 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RE1RD_1LA1RC_0RB0LD_1RG---_1LG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13720_09 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RF1LD_1LE0LG_0LB1RF_1RB1LA_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0LF1RD_1RE0RG_0RB1LF_1LB1RA_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13720_10 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RF1LD_1LE1LG_0LB1RF_1RB1LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0LF1RD_1RE1RG_0RB1LF_1LB1RA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13720_11 : ~halts (TM_from_str "1RB0LD_1LC0RF_0RG1LD_0LE0RA_1LA0RA_1RC---_0LE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0LF_0LG1RD_0RE0LA_1RA0LA_1LC---_0RE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13720_12 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA0LD_0RE1LB_1RC---_0RA0RG_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13720_13 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA0LD_0RE1LB_1RC---_0RE0RG_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G F [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_13720_14 : ~halts (TM_from_str "1RB0LD_1LC0RF_1LA0LD_0RE1LB_1RC---_1LB0RG_1RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A G [1] [1] [0;1;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1;1] 15000%N. Qed.
