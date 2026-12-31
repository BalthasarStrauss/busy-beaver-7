(* SBC7_19232.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19232) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_19232_00 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LE0LD_1RA0LF_1RD0LB_1LC0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D A [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_19232_01 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LE0LD_1RA0LF_1RD0LB_1LC0LF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D A [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=011011 d1a=- *)
Lemma sbc7_19232_02 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LE0LD_1RA0LF_1RD0LF_1LC0LF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D A [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_19232_03 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LF0LD_1LA---_1RF0RC_1LA1RG_0RB0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F E [0] [1] [1;0;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19232_04 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LF0LD_1RA1LF_1RA0LB_0RE1LF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19232_05 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LF1LD_0RB0RA_1RF1LC_1LA1RD_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C D E [1] [1] [1;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19232_06 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LG0LD_1RA0LF_1RD0LB_1LC0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A D [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19232_07 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LG0LD_1RA0LF_1RD0LB_1LC0LF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A D [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19232_08 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LG0LD_1RA0LF_1RD0LF_1LC0LB_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A D [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19232_09 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LG0LD_1RA0LF_1RD0LF_1LC0LF_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A D [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_19232_10 : ~halts (TM_from_str "1RB0RG_1LC0RE_0LG0LD_1RE0LG_1RF1RB_---1RA_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G E B [0] [0] [1] [0] [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_19232_11 : ~halts (TM_from_str "1RB0RG_1LC0RE_0RA0LD_1LA1RC_0RF---_1RD1LF_0LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [0;0;1] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=100101 d1=001101 d1a=001 *)
Lemma sbc7_19232_12 : ~halts (TM_from_str "1RB0RG_1LC0RE_0RA0LD_1LA1RC_0RF---_1RD1RC_0LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [0;0;1] [1] [1;0;0;1;0;1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_19232_13 : ~halts (TM_from_str "1RB0RG_1LC0RE_0RD0LB_0RA0LE_0LF0LF_1RC1RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A D [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19232_14 : ~halts (TM_from_str "1RB0RG_1LC0RE_0RD0LB_0RA0LE_0LF0RB_1RC1RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B A [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.
