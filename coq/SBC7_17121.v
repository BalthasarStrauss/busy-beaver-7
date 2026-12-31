(* SBC7_17121.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17121) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17121_00 : ~halts (TM_from_str "1RB1RF_0LC---_0LG1LD_1LE0LC_1RA0RC_0RE0RA_0LG1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17121_01 : ~halts (TM_from_str "1RB1RF_0LC---_0LG1LD_1LE0LC_1RA0RC_0RE0RA_0RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17121_02 : ~halts (TM_from_str "1RB1RF_0LC---_0LG1LD_1LE0LC_1RA0RC_0RE0RA_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17121_03 : ~halts (TM_from_str "1RB1RF_0LC---_0LG1LD_1LE0LC_1RA0RG_0RE0RA_0LB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17121_04 : ~halts (TM_from_str "1RB1RF_0LC---_0LG1LD_1LE0LC_1RA0RG_0RE0RA_0LC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17121_05 : ~halts (TM_from_str "1RB1RF_0LC---_0LG1LD_1LE0LC_1RA0RG_0RE0RA_0LG1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17121_06 : ~halts (TM_from_str "1RB1RF_0LC---_0LG1LD_1LE0LC_1RA0RG_0RE0RA_0RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17121_07 : ~halts (TM_from_str "1RB1RF_0LC---_0LG1LD_1LE0LG_1RA0RC_0RE0RA_0LC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17121_08 : ~halts (TM_from_str "1RB1RF_0LC---_0LG1LD_1LE0LG_1RA0RC_0RE0RA_0LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17121_09 : ~halts (TM_from_str "1RB1RF_0LC---_0LG1LD_1LE0LG_1RA0RC_0RE0RA_0LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17121_10 : ~halts (TM_from_str "1RB1RF_0LC---_0LG1LD_1LE0LG_1RA0RC_0RE0RA_0LG1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17121_11 : ~halts (TM_from_str "1RB1RF_0LC---_0LG1LD_1LE0LG_1RA0RC_1RE0RA_0LG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17121_12 : ~halts (TM_from_str "1RB1RF_0LC---_0LG1LD_1LE0LG_1RA0RC_1RE0RA_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17121_13 : ~halts (TM_from_str "1RB1RF_0LC---_0LG1LD_1LE0LG_1RA0RG_0RE0RA_0LC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17121_14 : ~halts (TM_from_str "1RB1RF_0LC---_0LG1RD_0RE0LG_0RF0RD_1LC1RA_0LA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.
