(* SBC7_19607.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19607) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19607_00 : ~halts (TM_from_str "1RB1LD_1LC1RG_0LG0RA_0LE0RF_1RF0LA_0RB---_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19607_01 : ~halts (TM_from_str "1RB1LD_1LC1RG_0LG1RA_0LB0RE_---0RF_0RB0RD_1RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19607_02 : ~halts (TM_from_str "1RB1LD_1LC1RG_0LG1RA_0RB0RE_0LB0RF_0RB---_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19607_03 : ~halts (TM_from_str "1RB1LD_1LC1RG_0RA0RA_0LE0RF_1RF0LA_0RB---_0RD0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19607_04 : ~halts (TM_from_str "1RB1LD_1LC1RG_0RA0RA_0LE0RF_1RF0LA_0RB---_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19607_05 : ~halts (TM_from_str "1RB1LD_1LC1RG_0RC0LD_1RE1LF_0RF0LC_0LA0RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LG_0LC0RD_1LE1RF_0LF0RC_0RA0LB_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19607_06 : ~halts (TM_from_str "1RB1LD_1LC1RG_0RE0RA_0LE0RF_1RF0LA_0RB---_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19607_07 : ~halts (TM_from_str "1RB1LD_1LC1RG_0RE0RA_0LE0RF_1RF0LA_0RB---_0RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_19607_08 : ~halts (TM_from_str "1RB1LD_1LC1RG_1LD0LC_0LE1LG_0LF0RA_0RG---_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LG_1RD0RC_0RE1RG_0RF0LA_0LG---_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C B [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_19607_09 : ~halts (TM_from_str "1RB1LD_1LC1RG_1LE0RA_0LC---_1LF1LE_1LA1LC_0RA1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LG_1RE0LA_0RC---_1RF1RE_1RA1RC_0LA1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat G C E [1] [1] [1;0;1] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=01101 d1=00101 d1a=- *)
Lemma sbc7_19607_10 : ~halts (TM_from_str "1RB1LD_1LC1RG_1LE1RA_1RC0RD_1RC0LF_1LC0LE_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_1RC1LG_1RE1LA_1LC0LD_1LC0RF_1RC0RE_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E F [1] [0] [1] [0] [0;1;1;0;1] [0;0;1;0;1] [1;0;0;0;1] (@nil Sym) [0;1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_19607_11 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1RE_1LC0RC_0RD0RF_0RA1LG_0LG0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C E [0] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_19607_12 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1RF_0LE0RA_1LC0RB_0RG0RE_0RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_19607_13 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1RF_0LG0LE_1LC0RB_0RG0RE_1LC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_19607_14 : ~halts (TM_from_str "1RB1LD_1RC---_0LA1RF_1LC0LE_1LC0LF_0RG0RE_0RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G C [0] [0] [1;0] [0] [1;1;1;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
