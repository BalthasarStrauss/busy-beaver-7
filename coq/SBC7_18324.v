(* SBC7_18324.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18324) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18324_00 : ~halts (TM_from_str "1RB0LB_1LC0LG_1RE0LD_1RE1LA_1RF0RE_1LC0RD_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat B E F [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=011 d1=111 d1a=1 *)
Lemma sbc7_18324_01 : ~halts (TM_from_str "1RB0LB_1LC0RB_1LD0LB_1RE1LC_1RG0RF_---0LD_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [0] [1] [0] [0;1;1] [1;1;1] [1;1;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_18324_02 : ~halts (TM_from_str "1RB0LB_1LC0RB_1LD0LB_1RE1LC_1RG1RF_---1RG_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18324_03 : ~halts (TM_from_str "1RB0LB_1LC0RD_0LG0LD_1RE1LF_1RB0RA_0RA1LG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18324_04 : ~halts (TM_from_str "1RB0LB_1LC0RD_0LG0LD_1RE1LF_1RB0RE_0RA0LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18324_05 : ~halts (TM_from_str "1RB0LB_1LC0RD_0LG0LD_1RE1LF_1RB0RE_0RA1LF_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18324_06 : ~halts (TM_from_str "1RB0LB_1LC0RD_0LG0LD_1RE1LF_1RB0RE_0RA1LG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_18324_07 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LB_---0RE_1RF0RG_0RA0RE_0RG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1;1;0] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_18324_08 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LB_---1RE_1LB0RF_0RA0RG_1RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E G [1] [1] [0;1;1] [1] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18324_09 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LB_0RA0RE_1RD0RF_0RG---_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18324_10 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LB_0RA0RE_1RF0RG_0RA0RE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_18324_11 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LB_0RE1LD_0RA0RF_1RE0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [1] [0] [0;1;1] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18324_12 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LB_0RF0RE_1RD0RG_1RB0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18324_13 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LB_0RF0RE_1RD0RG_1RC0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101001 d1=001001 d1a=001 *)
Lemma sbc7_18324_14 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LB_1RE0RD_---0RF_0RA0RG_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B E F [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;0;1] 15000%N. Qed.
