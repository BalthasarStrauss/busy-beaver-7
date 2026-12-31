(* SBC7_18527.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18527) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18527_00 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RG_0LA0RB_0LF1LD_0RB1RB_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18527_01 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RG_0LA0RB_0RF1LD_0LB---_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18527_02 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RG_0LA0RB_0RF1LD_0LB---_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18527_03 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RG_0LA0RB_0RF1LD_0LB0LB_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18527_04 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RG_0LA0RB_0RF1LD_0LB1LD_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18527_05 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RG_0LA0RB_0RF1LD_0LB1RA_0RD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18527_06 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RG_0LA0RB_0RF1LD_1LD---_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18527_07 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RG_0LA0RB_0RF1LD_1LD---_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18527_08 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RG_0LA0RB_0RF1LD_1LD0LB_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18527_09 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RG_0LA0RB_0RF1LD_1LD0LE_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18527_10 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RG_0LA0RB_0RF1LD_1LD1RA_0RD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18527_11 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RG_0LA0RB_0RF1LD_1LD1RD_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18527_12 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RG_0LA0RB_0RF1LD_1LE0LB_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18527_13 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RG_0LA0RB_0RF1LD_1LE0LB_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18527_14 : ~halts (TM_from_str "1RB0LE_0RC---_1LD1RG_0LA0RB_0RF1LD_1LE0LB_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
