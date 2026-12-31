(* SBC7_14533.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14533) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14533_00 : ~halts (TM_from_str "1RB0RB_0LC---_0LD1RD_0RE1LF_1LF1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14533_01 : ~halts (TM_from_str "1RB0RB_0LC---_0LF0LD_0RE1LC_1RA1RF_1RG1LC_0RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14533_02 : ~halts (TM_from_str "1RB0RB_0LC---_0RD0LB_0RE1LF_1LF1RG_0LG0RA_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14533_03 : ~halts (TM_from_str "1RB0RB_0LC---_0RD0LC_0RE1LF_1LC1RG_0LG0RA_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14533_04 : ~halts (TM_from_str "1RB0RB_0LC---_0RD0LC_0RE1LF_1LF1RG_0LG0RA_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14533_05 : ~halts (TM_from_str "1RB0RB_0LC---_0RD0RB_0RE1LF_1LC1RG_0LG0RA_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14533_06 : ~halts (TM_from_str "1RB0RB_0LC---_0RD0RD_0RE1LF_1LC1RG_0LG0RA_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14533_07 : ~halts (TM_from_str "1RB0RB_0LC---_0RD1LC_0RG1LE_0LF0RA_1RD0LD_1LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D F B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14533_08 : ~halts (TM_from_str "1RB0RB_0LC---_0RD1RD_0RE1LF_1LF1RG_0LG0RA_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14533_09 : ~halts (TM_from_str "1RB0RB_0LC---_0RE0LD_1LC1RG_0RD1LF_0LG0RA_1RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14533_10 : ~halts (TM_from_str "1RB0RB_0LC---_0RE0LD_1RE0LE_0RF1LG_1LG1RD_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14533_11 : ~halts (TM_from_str "1RB0RB_0LC---_0RE1LD_1LC1RG_0RD1LF_0LG0RA_1RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14533_12 : ~halts (TM_from_str "1RB0RB_0LC---_0RE1RD_1RE0LE_0RF1LG_1LG1RD_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14533_13 : ~halts (TM_from_str "1RB0RB_0LC---_0RF0RD_0LE0RA_1RF0LF_0RG1LD_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14533_14 : ~halts (TM_from_str "1RB0RB_0LC---_0RF1RD_1LC1RE_1RF0LF_0RD1LG_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
