(* SBC7_19236.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19236) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19236_00 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA0LD_0LE---_1RD0LF_0RB0LG_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G E [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19236_01 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA0LD_0LE---_1RD0LF_0RB0LG_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G E [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_19236_02 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA0LD_1LA1LF_1RF---_0RC0RC_0RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E C [1] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19236_03 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA0LD_1LE1RE_0RF0RF_1LE0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C G E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19236_04 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA0LD_1RA1LF_1RA0LB_0RE0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19236_05 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA0LD_1RA1LF_1RA0LB_0RE1LF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19236_06 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA0LD_1RA1LF_1RA0LB_0RF0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19236_07 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RA0LD_1RA1LF_1RA1LF_0RF0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19236_08 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RB0LD_1RA1LF_1RD0LB_0RE1RC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A D [1] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19236_09 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RB1LD_0RE1RE_1RA0LF_1LC0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19236_10 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RB1LD_0RE1RE_1RA0LF_1LC0LF_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19236_11 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RB1LD_0RE1RG_1RA0LF_1LC---_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19236_12 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RB1RD_---1LE_1RA0LF_1LC0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19236_13 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RB1RD_1LC1LE_1RA0LF_1LC0LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19236_14 : ~halts (TM_from_str "1RB0RG_1LC0RE_1RD0LB_0LA1LB_0LF0LE_1RC0RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A D [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;1;0] 15000%N. Qed.
