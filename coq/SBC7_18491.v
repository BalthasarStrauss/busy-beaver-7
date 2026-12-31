(* SBC7_18491.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18491) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_18491_00 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RD_1RG1LE_0RE0LC_1LG---_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_18491_01 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RG_0LE0LE_1LA0LC_0RB---_1RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [0] [0;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_18491_02 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RG_0LE0LE_1LA0LC_0RB---_1RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [0] [0;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18491_03 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RG_0LE0LE_1LA0LC_0RB---_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F G [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_18491_04 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RG_0LE0LE_1LA0LE_0RB---_1RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [0] [0;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_18491_05 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RG_0LE0LE_1LA0LE_0RB---_1RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [0] [0;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_18491_06 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RG_0LE0LE_1LA0LE_0RB---_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [0] [0;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_18491_07 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RG_0LE1RD_1LA0LC_0RB---_1RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [0] [0;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_18491_08 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RG_0LE1RD_1LA0LC_0RB---_1RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [0] [0;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_18491_09 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RG_0LE1RD_1LA0LC_0RB---_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [0] [0;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_18491_10 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RG_0LE1RD_1LA0LE_0RB---_1RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [0] [0;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_18491_11 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RG_0LE1RD_1LA0LE_0RB---_1RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [0] [0;1;0] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_18491_12 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RG_0LE1RD_1LA0LE_0RB---_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F G [1] [0] [0;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18491_13 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RG_0RE1LD_0LA0LC_1RC---_1RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18491_14 : ~halts (TM_from_str "1RB0LD_1RC0RF_1LA0RG_0RE1LD_0LA0LC_1RC---_1RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
