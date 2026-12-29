(* SBC7_5221.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5221) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5221_00 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB0LD_1RE0LF_1LD---_1LA0LB_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5221_01 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB0LD_1RE0LF_1LD---_1LA0LF_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5221_02 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB0LD_1RE0LF_1LD---_1LA0LF_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5221_03 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB1LD_0LE---_0LF0LE_0RB1RB_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_5221_04 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB1LD_0LE---_1LF0LB_0RB0LB_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5221_05 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB1LD_0LE---_1LF0LE_1RB0LE_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5221_06 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB1LD_0RD1LE_0LF---_1LA0LB_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5221_07 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB1LD_0RE---_0LF1LE_1LA0LD_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5221_08 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB1LD_1RE---_0RF1LF_1LA0LF_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5221_09 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB1LD_1RE---_1LA1LF_0RF0LE_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5221_10 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB1LD_1RE---_1LA1LF_1LA0LF_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5221_11 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB1LD_1RE---_1LC1LF_1LA0LF_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5221_12 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB1LD_1RE---_1LE1LF_1LA0LF_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5221_13 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB1LD_1RE---_1LF1LF_1LA0LF_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5221_14 : ~halts (TM_from_str "1RB0RC_1LA0RG_0RB1LD_1RE---_1RC1LF_1LA0LF_1RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
