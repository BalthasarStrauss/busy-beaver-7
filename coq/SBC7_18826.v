(* SBC7_18826.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18826) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18826_00 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LG0LD_1RA1LF_1RA0LB_0RE1LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18826_01 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LG0LD_1RA1LF_1RA0LB_0RE1LG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18826_02 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LG0LD_1RA1LF_1RA0LB_0RF0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18826_03 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LG0LD_1RA1LF_1RA0LB_0RF0LB_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18826_04 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LG0LD_1RA1LF_1RA1LF_0RF0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C E A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18826_05 : ~halts (TM_from_str "1RB0RA_1LC0RE_0LG0LD_1RA1LF_1RA1LG_0RF0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_18826_06 : ~halts (TM_from_str "1RB0RA_1LC0RE_0RA0LD_1RE0LC_0LF0RC_1RB0LG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A C [0] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18826_07 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LB_1RA0LB_0LA0RF_0RA1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18826_08 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA0LC_0RF0LB_0LD0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18826_09 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA0LC_0RF0LB_0LD1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18826_10 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA0LC_0RF0LC_0LD0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18826_11 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA0LC_0RF0LC_0LD1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18826_12 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA0LC_0RF1RF_0LD0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18826_13 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA0LC_0RF1RG_0LD0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18826_14 : ~halts (TM_from_str "1RB0RA_1LC0RE_1LD0LC_1RA0LC_0RF1RG_0LD0RA_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
