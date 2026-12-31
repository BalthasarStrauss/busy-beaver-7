(* SBC7_13636.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13636) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13636_00 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RF_1RE0LB_1LE0LA_0RG1RG_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13636_01 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RF_1RE0LB_1LE0LF_0RG1RG_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13636_02 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RF_1RE1RG_1LE0LF_0RG0LD_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13636_03 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RF_1RE1RG_1LE0LF_0RG1RG_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13636_04 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RG_0RE0LB_1LD1LF_0LA0RB_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13636_05 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RG_0RE0LB_1LF0LB_0LA0RB_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13636_06 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RG_0RE0LB_1LF0LD_0LA0RB_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13636_07 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RG_0RE0LB_1LF0RB_0LA1LD_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13636_08 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RG_0RE0LB_1LF0RB_0LA1LD_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13636_09 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RG_0RE0LB_1LF1LB_0LA0RD_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13636_10 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RG_0RE0LB_1LF1RG_0LA0RD_0RF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13636_11 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RG_0RE0LD_1LF1RA_0LA0RB_0RF1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13636_12 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RG_0RE0LD_1LF1RC_0LA0RB_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13636_13 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RG_0RE0LD_1LF1RD_0LA0RB_0RF1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13636_14 : ~halts (TM_from_str "1RB0LD_0RC---_0LD1RG_0RE1LD_1LF0LB_0LA0RB_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
