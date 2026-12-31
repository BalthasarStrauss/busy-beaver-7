(* SBC7_15076.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15076) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15076_00 : ~halts (TM_from_str "1RB0RF_1RC0LG_1LD0RG_1RA0LE_0RC0LB_0LB1RE_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=111 d1=100 d1a=- *)
Lemma sbc7_15076_01 : ~halts (TM_from_str "1RB0RF_1RC0LG_1LD1RA_0LE1LE_1LB0LA_1LC0LD_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0RG_1RD1LA_0RE1RE_1RB0RA_1RC0RD_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D E [1] [1] [1;1] [1] [1;1;1] [1;0;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=101110 d1=101010 d1a=- *)
Lemma sbc7_15076_02 : ~halts (TM_from_str "1RB0RF_1RC0RA_0LD0LB_1LE1LD_0LA0LG_1RB1LC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LA_0RD0RB_1RE1RD_0RA0RG_1LB1RC_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B D [1] [0] [0;1;0;1] [0] [1;0;1;1;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=- *)
Lemma sbc7_15076_03 : ~halts (TM_from_str "1RB0RF_1RC0RA_0LD0RG_1LE1LD_1RB0LB_0RC0LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LA_0RD0LG_1RE1RD_1LB0RB_0LC0RB_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B D [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15076_04 : ~halts (TM_from_str "1RB0RF_1RC0RA_0LD1LG_1LB1RE_1RF0LF_0RD0RC_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15076_05 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD0LE_1LE0LD_1RF1LD_---0RG_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_15076_06 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD0LE_1RA0LC_1LA1RC_1RG0RB_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C G A [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15076_07 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD0LF_1RB1LE_1LG0LD_---1RB_1LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1LC0LA_1RD0RF_1LB1RE_1RG0RD_---1LB_1RD1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15076_08 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1RC_1RE0LC_---1RA_0LB1RG_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15076_09 : ~halts (TM_from_str "1RB0RF_1RC0RA_1LD1RC_1RE0LC_---1RA_1LG1RG_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15076_10 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD0LE_0LC---_0LF1LE_1RF0LG_0RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15076_11 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD0LE_0LC1LF_0LF1LE_1RG1RB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15076_12 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD0LE_0LC1RG_0LF1LE_1RC1RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15076_13 : ~halts (TM_from_str "1RB0RF_1RC0RA_1RD0LE_0LC1RG_0LF1LE_1RC1RB_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_15076_14 : ~halts (TM_from_str "1RB0RF_1RC0RB_0RD0LC_1LE1RG_1LF1RE_1RB0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B D [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.
