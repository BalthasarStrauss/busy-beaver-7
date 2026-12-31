(* SBC7_13447.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13447) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13447_00 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0RG_1LE1RF_0RE1LC_1RA0RD_0LB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13447_01 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0RG_1LE1RF_1RD1LC_1RA0RD_0LB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13447_02 : ~halts (TM_from_str "1RB0LC_1LA---_1RD0RG_1LE1RF_1RD1LC_1RA0RD_0LB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13447_03 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LA_0LE1LF_1RF0RD_1LE1RG_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13447_04 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LA_0RD1LE_1LF1RG_1RE0RD_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13447_05 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LA_1LD1LE_1RF0RA_1LE1RG_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13447_06 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LA_1LE1LD_1RF0RD_0LE1RG_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13447_07 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LA_1LE1LD_1RF0RD_1LE1RG_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13447_08 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LA_1LE1LF_1RF0RD_1LE1RG_1RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13447_09 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LA_1LE1RG_0RE1LF_1RD0RA_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13447_10 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LA_1LE1RG_1RD0LF_0RD1RD_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G D [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13447_11 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LA_1LE1RG_1RD0RF_---1LD_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13447_12 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LA_1LE1RG_1RD0RF_1LE1LF_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13447_13 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LA_1LE1RG_1RD1LF_1RD0RA_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13447_14 : ~halts (TM_from_str "1RB0LC_1LA---_1RD1LA_1RE1RF_1RD1LE_1RA0RG_1LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F G [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
