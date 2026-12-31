(* SBC7_16795.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16795) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16795_00 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD0RA_0LG0LE_1RD0LF_0LB---_1RB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C A [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_16795_01 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD0RA_1LG0LE_0RC0LF_0LB---_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_16795_02 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD0RD_1LA0LE_1LD1RD_0RB0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_16795_03 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD0RD_1LA0LE_1LD1RD_0RB0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_16795_04 : ~halts (TM_from_str "1RB1RC_1RC0RF_1LD0RE_---0LE_1RB1LF_1LG0LC_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F E [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_16795_05 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LA0RD_1LE1LD_1LC0LF_1LE0RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0LG_1RA0LD_1RE1RD_1RC0RF_1RE0LA_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E F [1] [1] [0;0;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_16795_06 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LA0RD_1LE1LF_1LC0LF_1LE0RA_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC0LG_1RA0LD_1RE1RF_1RC0RF_1RE0LA_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E F [1] [1] [0;0;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16795_07 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LD0LE_0RB1LA_---0LF_0LB1RD_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A G C [1] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_16795_08 : ~halts (TM_from_str "1RB1RC_1RC0RG_1LD0RF_0RD0LE_0LA0LF_1RA1LD_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [1] [1;0;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16795_09 : ~halts (TM_from_str "1RB1RC_1RC0RG_1RD---_1LD0LE_1RF1RD_0LG0RA_0RF1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16795_10 : ~halts (TM_from_str "1RB1RC_1RC0RG_1RD0RA_1LE1LC_0RF0LE_0LD1LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16795_11 : ~halts (TM_from_str "1RB1RC_1RC1LA_0RD0RB_0LE0LG_1LF0LC_0RB1LD_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RA_0LD0LB_0RE0RG_1RF0RC_0LB1RD_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C C D [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16795_12 : ~halts (TM_from_str "1RB1RC_1RC1LA_1LD0RB_1LE0LD_1LA0LF_0LD1LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RA_1RD0LB_1RE0RD_1RA0RF_0RD1RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16795_13 : ~halts (TM_from_str "1RB1RC_1RC1LC_0RD0LE_0LE0RF_1RF1LA_0RG---_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16795_14 : ~halts (TM_from_str "1RB1RC_1RC1LC_0RD0LE_1LA1RE_0RF1LA_0LB0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
