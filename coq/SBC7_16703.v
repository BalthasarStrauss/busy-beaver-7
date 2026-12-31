(* SBC7_16703.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16703) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16703_00 : ~halts (TM_from_str "1RB1RC_0RC---_0LD1RG_0RE0LD_1LF1LF_0LA0RB_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16703_01 : ~halts (TM_from_str "1RB1RC_0RC---_0LD1RG_0RE0LD_1LF1RA_0LA0RB_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16703_02 : ~halts (TM_from_str "1RB1RC_0RC---_0LD1RG_0RE0LD_1LF1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16703_03 : ~halts (TM_from_str "1RB1RC_0RC---_0LD1RG_1RE0LD_1LF0RB_0RF0LA_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16703_04 : ~halts (TM_from_str "1RB1RC_0RC---_0LD1RG_1RE0LD_1LF0RB_0RF0LA_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16703_05 : ~halts (TM_from_str "1RB1RC_0RC---_0LD1RG_1RE0LD_1LF0RB_0RF0LA_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16703_06 : ~halts (TM_from_str "1RB1RC_0RC---_0LD1RG_1RE0LD_1LF0RB_0RF0LA_0RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16703_07 : ~halts (TM_from_str "1RB1RC_0RC---_0LD1RG_1RE0LD_1LF0RB_0RF0LA_0RE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16703_08 : ~halts (TM_from_str "1RB1RC_0RC---_0LD1RG_1RE0LD_1LF0RB_0RG0LA_0RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16703_09 : ~halts (TM_from_str "1RB1RC_0RC---_0LD1RG_1RE0LD_1LF0RB_1LA0LA_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16703_10 : ~halts (TM_from_str "1RB1RC_0RC---_0LD1RG_1RE0LD_1LF0RB_1RG0LA_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16703_11 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RF_1RF0LC_0RA1LG_0RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16703_12 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RG_0LF1LA_1RG1RF_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C G C [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16703_13 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RG_0LF1LG_1RG1RD_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F A D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16703_14 : ~halts (TM_from_str "1RB1RC_0RC---_0RD0LC_1LE0RG_0LF1LG_1RG1RD_0RA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F D A [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.
