(* SBC7_18325.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18325) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18325_00 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LA0LB_1RG0RE_1RF1RD_0RA0RE_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G F [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_18325_01 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LD0LB_1RE0LB_---0RF_0RA0RG_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [0] [1;0;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18325_02 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LG0LD_1RE1LF_1RB0RA_0RA0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18325_03 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LG0LD_1RE1LF_1RB0RA_0RA0LB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18325_04 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LG0LD_1RE1LF_1RB0RA_0RF0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18325_05 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LG0LD_1RE1LF_1RB0RE_0RA0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18325_06 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LG0LD_1RE1LF_1RB0RE_0RA0LB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18325_07 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LG0LD_1RE1LF_1RB0RE_0RA1LF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18325_08 : ~halts (TM_from_str "1RB0LB_1LC0RD_1LG0LD_1RE1LF_1RB0RE_0RF0LB_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D E [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18325_09 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RD0LB_0LA1RE_1RF0RG_0RA0RE_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18325_10 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RE0LD_1RE1LF_1RB0RA_0RA0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat G E B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18325_11 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RE0LD_1RE1LF_1RB0RA_0RA1LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18325_12 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RE0LD_1RE1LF_1RB0RA_0RA1LG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18325_13 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RE0LD_1RE1LF_1RB0RE_0RA1LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18325_14 : ~halts (TM_from_str "1RB0LB_1LC0RD_1RE0LD_1RE1LF_1RB0RE_0RA1LG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E B [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
