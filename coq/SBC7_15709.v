(* SBC7_15709.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15709) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_15709_00 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD1RE_0LA0RB_1RF0LD_0RA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E G [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15709_01 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD1RE_0LA0RB_1RF0LD_0RA1RG_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_15709_02 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD1RE_0LA0RB_1RF0LD_0RA1RG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E G [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_15709_03 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD1RE_0LA0RB_1RF0LG_0RA0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E B [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15709_04 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD1RE_0LA1RB_0RF1RD_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15709_05 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD1RE_0LA1RB_0RF1RF_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_15709_06 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD1RE_0LA1RG_1RF0LD_0RA0RB_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D E B [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15709_07 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD1RE_0LE0LG_0RF1RF_0LA0RB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15709_08 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD1RE_0LE1RB_0RF1RF_0LA0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15709_09 : ~halts (TM_from_str "1RB1LD_0RC0LE_1LD1RG_0RE1RB_---1LF_0LA0RB_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15709_10 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD---_1LB0RG_0LF0LB_1RB0LB_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15709_11 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD---_1LB0RG_0LF0LE_1RB0LB_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15709_12 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD---_1LB0RG_0LF1RB_1RB0LB_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15709_13 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD---_1LB0RG_1LF0LB_1RG1RB_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15709_14 : ~halts (TM_from_str "1RB1LD_0RC0LE_1RD---_1LE0RG_0LF0LE_1RB0LB_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
