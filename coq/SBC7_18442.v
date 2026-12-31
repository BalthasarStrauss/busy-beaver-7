(* SBC7_18442.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18442) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18442_00 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA1RC_1LA1LB_1RF1RA_1RG1RA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_18442_01 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA1RC_1LB1RD_1RF0RA_0LE1RG_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;1;0;1;0] (@nil Sym) [1;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18442_02 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA1RD_1LA1LB_1RF1RA_0RG1RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_18442_03 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA1RD_1LA1LB_1RF1RA_1RG1RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E A [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18442_04 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA1RD_1LA1LB_1RF1RA_1RG1RA_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_18442_05 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LA1RD_1LA1LB_1RF1RA_1RG1RA_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18442_06 : ~halts (TM_from_str "1RB0LD_0LC0RE_1LF1RD_1RE1LF_0RC1LG_0LD1RA_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18442_07 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RB1RD_1LA0LB_1RF0LB_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18442_08 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RB1RD_1LA0LB_1RF0LD_1RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18442_09 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RD0LB_1LA0LB_1RF0LB_0RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18442_10 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RD0LB_1LA0LB_1RF0RG_0RB0RF_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18442_11 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RD0LB_1LA0LG_1RF0LB_0RB0RF_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18442_12 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RD0LB_1LA0LG_1RF0LG_0RB0RF_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18442_13 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RD0LC_1LA0LB_1RF0LB_0RB0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18442_14 : ~halts (TM_from_str "1RB0LD_0LC0RE_1RD0LC_1LA0LG_1RF0LB_0RB0RF_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
