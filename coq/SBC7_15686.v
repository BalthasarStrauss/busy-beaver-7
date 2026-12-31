(* SBC7_15686.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15686) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15686_00 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA0RF_0RD1RB_0RG0LC_1LB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15686_01 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA0RF_0RD1RB_0RG0LC_1LB1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15686_02 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA0RF_0RD1RB_0RG0LC_1LB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15686_03 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA0RF_0RD1RB_0RG0LC_1LF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15686_04 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA0RF_0RD1RB_0RG0LC_1LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15686_05 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA0RF_0RD1RB_0RG0LC_1RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15686_06 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA0RF_0RD1RB_0RG0LC_1RE1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15686_07 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA0RF_0RD1RB_0RG0LC_1RE1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15686_08 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA0RF_0RD1RB_0RG0LG_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15686_09 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA0RF_0RD1RD_0RC0LG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15686_10 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA0RF_0RD1RD_0RC0LG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15686_11 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA0RF_0RD1RD_0RG0LC_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D G [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15686_12 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA0RF_0RD1RG_0RC0LC_1LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15686_13 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA0RF_0RD1RG_0RC0LG_0LF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15686_14 : ~halts (TM_from_str "1RB1LD_0RC---_1LD1RE_0LA0RF_0RD1RG_0RC0LG_0LF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
