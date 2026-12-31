(* SBC7_13363.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13363) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13363_00 : ~halts (TM_from_str "1RB0LC_0LA---_1RD0LF_1RE0RG_1RA0RD_1LC1RF_0LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13363_01 : ~halts (TM_from_str "1RB0LC_0LA---_1RD0LG_0LE1RF_1RA0RF_1RE0RA_1LC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G E A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13363_02 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LC_0LE1RG_1RA0RF_1RE0RA_1RE1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13363_03 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LD_0RE0LB_0RF0LE_1RG0RE_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E A [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_13363_04 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LD_0RE0LB_0RF0LE_1RG1RE_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F B [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13363_05 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LD_0RE0LB_0RF1RG_1LD0RE_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E A [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13363_06 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LD_0RE0LB_0RF1RG_1RG0RE_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E A [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_13363_07 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LD_0RE0LB_0RF1RG_1RG1RE_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A F B [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13363_08 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LD_1LE0LC_1RF0RC_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13363_09 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LE_0RE0LG_1LF0LC_1RF1RG_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E D [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_13363_10 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LE_0RE1LG_1LF0LC_1RF1RG_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E D [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13363_11 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LE_1RA1RG_1LF1LD_1RD0RC_0LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13363_12 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_0RE0LE_1LF1RG_0LC0RD_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13363_13 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_0RE0RG_1RA1RC_0LC0LG_0RE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13363_14 : ~halts (TM_from_str "1RB0LC_0LA---_1RD1LF_0RE0RG_1RA1RC_0LC0LG_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
