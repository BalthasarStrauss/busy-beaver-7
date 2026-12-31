(* SBC7_14938.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14938) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14938_00 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RE0LD_0LC1RB_1RA0RG_0RA0RA_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14938_01 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RE0LD_0LC1RB_1RA0RG_1LB0RA_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14938_02 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RE0LD_0LC1RB_1RA1RB_1RG0RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14938_03 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RE0LD_0LC1RB_1RA1RB_1RG0RA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_14938_04 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RE0LD_0LC1RB_1RA1RG_0RA0LG_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [0] [1;1] [0] [1;1;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14938_05 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RE0LD_0LC1RB_1RA1RG_0RA0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14938_06 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RE0LD_0LC1RB_1RA1RG_1LB0RA_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14938_07 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RE0LD_0LC1RB_1RA1RG_1LG0RA_---1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14938_08 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RE0LD_0LC1RB_1RA1RG_1LG0RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14938_09 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RE0LD_0LC1RG_1RA0LF_0RG0RA_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14938_10 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RE0LD_0RE1RG_0LB0RA_1LE1RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14938_11 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RE0LD_1LC1RG_0LB0RA_1LE1RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14938_12 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RE0LD_1LC1RG_0LB0RA_1LE1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14938_13 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RE0LD_1LC1RG_0LD0RA_1LE1RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14938_14 : ~halts (TM_from_str "1RB0RE_1LC1RF_1RE0LD_1LC1RG_1LG0RA_1LE1RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.
