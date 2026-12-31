(* SBC7_17115.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17115) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17115_00 : ~halts (TM_from_str "1RB1RF_0LB1LC_1LD0LD_1RE0RB_---1RF_1RG0RA_1RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17115_01 : ~halts (TM_from_str "1RB1RF_0LB1LC_1LD0LD_1RE0RB_1RB1RF_0RG0RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17115_02 : ~halts (TM_from_str "1RB1RF_0LB1LC_1LD0LG_1RE0RB_1LC1RF_0RD0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17115_03 : ~halts (TM_from_str "1RB1RF_0LB1LC_1LD0LG_1RE0RB_1RB1RF_0RD0RA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17115_04 : ~halts (TM_from_str "1RB1RF_0LB1RC_0LC1LD_1LE0LG_1RA0RC_0RE0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17115_05 : ~halts (TM_from_str "1RB1RF_0LB1RC_0LC1LD_1LE0LG_1RA0RC_0RE0RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_17115_06 : ~halts (TM_from_str "1RB1RF_0LB1RC_0RD---_1LE0RA_0LF0RD_0LG0LE_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17115_07 : ~halts (TM_from_str "1RB1RF_0LB1RC_0RD0LC_1LE1RG_0LA0RC_0LC---_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_17115_08 : ~halts (TM_from_str "1RB1RF_0LB1RC_1RD---_0LE0RA_1LF0RE_0LG1RA_1LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17115_09 : ~halts (TM_from_str "1RB1RF_0LC---_---1LD_1LE0LB_1RA0RC_0RG0RA_1LF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17115_10 : ~halts (TM_from_str "1RB1RF_0LC---_---1LD_1LE0LB_1RA0RC_0RG0RA_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17115_11 : ~halts (TM_from_str "1RB1RF_0LC---_---1LD_1LE0LB_1RA0RG_0RE0RA_0LG1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17115_12 : ~halts (TM_from_str "1RB1RF_0LC---_---1LD_1LE0LG_1RA0RG_0RE0RA_0LG1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17115_13 : ~halts (TM_from_str "1RB1RF_0LC---_0LA1LD_1LE0LB_1RA0RC_0RG0RA_1LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17115_14 : ~halts (TM_from_str "1RB1RF_0LC---_0LA1LD_1LE1LC_1RA0RC_0RG0RA_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
