(* SBC7_17119.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17119) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17119_00 : ~halts (TM_from_str "1RB1RF_0LC---_0LC1LD_1LE0RG_1RA0RC_0RG0RA_0RE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17119_01 : ~halts (TM_from_str "1RB1RF_0LC---_0LC1LD_1LE1LF_1RA0RC_0RG0RA_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17119_02 : ~halts (TM_from_str "1RB1RF_0LC---_0LC1LD_1LE1LF_1RA0RC_0RG0RA_0RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17119_03 : ~halts (TM_from_str "1RB1RF_0LC---_0LC1LD_1LE1LG_1RA0RC_0RE0RA_1RG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17119_04 : ~halts (TM_from_str "1RB1RF_0LC---_0LD1LC_1RE0LC_1RA0RA_1RG0RE_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17119_05 : ~halts (TM_from_str "1RB1RF_0LC---_0LD1LC_1RE0LC_1RA0RA_1RG0RE_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17119_06 : ~halts (TM_from_str "1RB1RF_0LC---_0LD1LC_1RE0LE_0RA0LB_0RG---_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17119_07 : ~halts (TM_from_str "1RB1RF_0LC---_0LD1LC_1RE0LE_0RA0LB_1LA0RG_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17119_08 : ~halts (TM_from_str "1RB1RF_0LC---_0LD1LC_1RE0LE_0RA0LC_0RG---_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17119_09 : ~halts (TM_from_str "1RB1RF_0LC---_0LD1LC_1RE1RF_1RA0RD_0RG0RE_1RE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17119_10 : ~halts (TM_from_str "1RB1RF_0LC---_0LD1LC_1RE1RF_1RD0RA_0RG0RE_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17119_11 : ~halts (TM_from_str "1RB1RF_0LC---_0LD1LD_1LE0LB_1RA0RC_0RG0RA_1RA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17119_12 : ~halts (TM_from_str "1RB1RF_0LC---_0LE1LD_1LE0LB_1RA0RC_0LG0RA_0RE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17119_13 : ~halts (TM_from_str "1RB1RF_0LC---_0LE1LD_1LE0LG_1RA0RC_0RE0RA_0LG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17119_14 : ~halts (TM_from_str "1RB1RF_0LC---_0LE1LD_1LE0LG_1RA0RC_0RG0RA_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
