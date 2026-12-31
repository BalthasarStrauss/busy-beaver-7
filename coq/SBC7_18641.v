(* SBC7_18641.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18641) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18641_00 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RD_0RF0LE_1LA0LC_0LA0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18641_01 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RD_0RG0LE_1LA0LF_1LD---_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18641_02 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RE_---1RE_1LA0LF_1LG1RE_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A B E [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18641_03 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RE_0LG0LE_1RB0LF_0RD0RC_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1011 d1a=- *)
Lemma sbc7_18641_04 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RF_---0LE_0LG1LF_1LA0LF_1RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F B [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1011 d1a=- *)
Lemma sbc7_18641_05 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RF_---0LE_0LG1LF_1LA0LF_1RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F B [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18641_06 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD0RF_0LG0LA_0RF0LE_1LC1RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18641_07 : ~halts (TM_from_str "1RB0LE_1RC0RB_1LD1LE_0LF0LA_1LD1RG_0RA---_1LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_18641_08 : ~halts (TM_from_str "1RB0LE_1RC0RB_1RD1RG_1LA0RE_0RG1RF_0RA---_0LD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_18641_09 : ~halts (TM_from_str "1RB0LE_1RC0RC_0LD0RB_1RF1LA_1LD0LG_0RA1LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B C [1] [0] [0;1;1] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18641_10 : ~halts (TM_from_str "1RB0LE_1RC0RC_1LD0LG_1RA0RE_1RC1LF_0LA0RD_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18641_11 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD---_1LA0RE_1RG1LF_0RF0LD_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18641_12 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD---_1LA0RF_1LA0LE_0RG0LA_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18641_13 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD---_1LA0RF_1LA0LE_0RG0LD_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18641_14 : ~halts (TM_from_str "1RB0LE_1RC0RC_1RD---_1LA0RF_1LA0LE_0RG0LE_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
