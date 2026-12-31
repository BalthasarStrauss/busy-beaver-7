(* SBC7_14028.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14028) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14028_00 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LE0RD_1RC0RB_1LA1RE_0RG1LD_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14028_01 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LE1RD_---0RE_1LA0LB_1RG1RC_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14028_02 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LG1RD_1LA0LC_1LD0RA_1RB1LA_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LF_0RG1LD_1RA0RC_1RD0LA_1LB1RA_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14028_03 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RA0LD_0RB0LD_1LA1RC_1RG---_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14028_04 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RA0LD_0RB0LD_1LA1RC_1RG---_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14028_05 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RA0LD_0RB0LD_1LA1RC_1RG---_1RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14028_06 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RA0LD_0RB0LE_1LA1RC_1RG---_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14028_07 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RA0LD_0RB0LE_1LA1RC_1RG---_1LC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14028_08 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RA0LD_0RB0LE_1LA1RC_1RG---_1LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14028_09 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RA0LD_0RB0LF_1LA1RC_1RG---_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14028_10 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RA0LD_0RB0LG_1LA1RC_1RG---_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14028_11 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RA0LD_0RB1LC_1LA1RC_1RG---_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14028_12 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RA0LD_0RB1LC_1LA1RC_1RG---_1LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14028_13 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RA0RD_0RB0LD_1LA1RC_1RG---_1LA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14028_14 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RA0RD_0RB0LD_1LA1RC_1RG---_1LD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
