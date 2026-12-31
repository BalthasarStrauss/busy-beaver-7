(* SBC7_15259.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15259) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15259_00 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0RF_1LE0RB_1RE1LC_0RG0LD_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15259_01 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0RF_1LE0RB_1RE1LC_0RG0LF_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B D [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15259_02 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0RF_1LE0RB_1RE1LC_1RG0LD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15259_03 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LA0RF_1LE0RB_1RE1LC_1RG0LD_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15259_04 : ~halts (TM_from_str "1RB1LA_0RC1RD_1LD1RG_0LE0RB_0RF0LB_0LA---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15259_05 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD---_1LA0RF_0RF0RB_1LG0LF_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15259_06 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD---_1LA0RG_1LF0RB_0RG1LD_0LE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B E [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15259_07 : ~halts (TM_from_str "1RB1LA_0RC1RE_0RD---_1LA0RG_1LF0RB_0RG1LD_1LF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15259_08 : ~halts (TM_from_str "1RB1LA_0RC1RG_0LD0LC_1LE---_1RA1LF_0LE0LG_0RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15259_09 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LE_1LE---_1LF1LB_1LC1RB_1LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A B G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=1 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15259_10 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LF_1LE---_1RB0LE_1LA1LE_1RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 1%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15259_11 : ~halts (TM_from_str "1RB1LA_0RC1RG_1RD0LF_1LE0RA_1RA0LF_0RG---_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A G B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15259_12 : ~halts (TM_from_str "1RB1LA_1LA0LC_0LD1LC_1RD1RE_0RA0RF_1RE0RG_---1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15259_13 : ~halts (TM_from_str "1RB1LA_1LA0LC_0LD1LC_1RD1RE_0RA0RF_1RE1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15259_14 : ~halts (TM_from_str "1RB1LA_1LA0LC_1RD1LC_1RE1LB_0RA1RF_0RE0RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
