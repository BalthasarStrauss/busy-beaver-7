(* SBC7_18387.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18387) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18387_00 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LB_0LB1RF_1LC0LB_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18387_01 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LB_0LB1RF_1LC0LC_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010 d1=110 d1a=1 *)
Lemma sbc7_18387_02 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD0LG_1LB0RB_1RF1RD_1RA---_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [1] [0] [1] [0] [0;1;0] [1;1;0] [1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18387_03 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD1LC_0LB0LB_1RF0LC_1RB1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [1] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18387_04 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD1LC_0LB0LB_1RF1LC_1RB1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [1] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_18387_05 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD1LC_1LC0LB_1RF0LC_1RB1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18387_06 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD1LC_1LC0LB_1RF1LC_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18387_07 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD1LC_1RC0LB_1RF0LB_1RB1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [1] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18387_08 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD1LC_1RC0LB_1RF1LC_1RB1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [1] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18387_09 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD1LC_1RE0LB_1RF1LC_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18387_10 : ~halts (TM_from_str "1RB0LC_1LA0RE_0RD1LC_1RE0LB_1RF1LC_1RB1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [1] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18387_11 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD---_1LA0LC_0RA0RF_1RE0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18387_12 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD---_1LA0LC_0RA0RF_1RE0RG_0RG0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E F [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18387_13 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_0RD1LB_0RF0RB_1RA1LC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [1] [0] [1] [0] [0;0;1;0] [1;0;1;0] [1;1;0;1] [1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18387_14 : ~halts (TM_from_str "1RB0LC_1LA0RE_1LD0LG_0RD1LB_1RF0RB_1RA1LD_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A E B [1] [0] [1] [0] [0;0;1;0] [1;0;1;0] [1;1;0;1] [1] [0;0;1;0] 15000%N. Qed.
