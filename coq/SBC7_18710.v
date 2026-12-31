(* SBC7_18710.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18710) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18710_00 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RA0LD_1RA1LE_0RE0LB_---1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18710_01 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RA0LD_1RA1LE_0RE0LB_---1RG_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18710_02 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RA0LD_1RA1LE_0RE0LB_0RG1RF_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A B [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18710_03 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RA0LD_1RA1LE_0RE0LB_1RB1RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18710_04 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RE0LD_0RE1LF_0LB0RA_1LG---_0LE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_18710_05 : ~halts (TM_from_str "1RB0LF_1LC0RD_1RE0LD_1RA1LE_0RA0LF_1LC0LG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_18710_06 : ~halts (TM_from_str "1RB0LF_1LC0RE_---1LD_1LA0RB_1RB1LA_1LG0LE_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_---1RD_1RA0LB_1LB1RA_1RG0RE_0RD0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E A E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18710_07 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LF0LD_1LA1RG_1RB1RC_1LD0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_0RF0RD_1RA1LG_1LB1LC_1RD0LA_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18710_08 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LF0RD_0RB1LE_1RD1RC_1LA0LG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18710_09 : ~halts (TM_from_str "1RB0LF_1LC0RE_0LF1LD_0RE---_1RG0LB_1LA1LD_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18710_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RC0LD_1LA0RF_1RD---_1RG1LC_1RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18710_11 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RC0LD_1LA0RF_1RD0LG_1RE1LC_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18710_12 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RC0LD_1LA0RF_1RD0RG_1RE1LC_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18710_13 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RC0LD_1LA0RF_1RD1LG_1RE1LC_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18710_14 : ~halts (TM_from_str "1RB0LF_1LC0RE_0RC0LD_1LA0RF_1RD1RG_1RE1LC_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G F [1] [1] [0;1] [1] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
