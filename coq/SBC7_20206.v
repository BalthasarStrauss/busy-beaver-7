(* SBC7_20206.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20206) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=00011 d1=11111 d1a=111 *)
Lemma sbc7_20206_00 : ~halts (TM_from_str "1RB1RE_0LC1RA_0LD1LC_1LA1RB_0RA0RF_1RC0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [1] [1;1] [1] [0;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_20206_01 : ~halts (TM_from_str "1RB1RE_0LC1RA_0LF0RD_1RE---_0RB0LE_0LD1LG_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1LA_0RF0LD_1LE---_0LB0RE_0RD1RG_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E G [1] [0] [0;1] [0] [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_20206_02 : ~halts (TM_from_str "1RB1RE_0LC1RA_1LD1RC_1RB0LC_0RD0RF_1RE0RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_20206_03 : ~halts (TM_from_str "1RB1RE_0LC1RA_1RB0LD_1LC1RD_0RC0RF_1RA0RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_20206_04 : ~halts (TM_from_str "1RB1RE_0LC1RA_1RB0LD_1LC1RD_0RC0RF_1RA0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_20206_05 : ~halts (TM_from_str "1RB1RE_0LC1RA_1RB0LD_1LC1RD_0RC0RF_1RE0RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_20206_06 : ~halts (TM_from_str "1RB1RE_0LC1RA_1RB0LD_1LC1RD_0RC0RF_1RE0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B E [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_20206_07 : ~halts (TM_from_str "1RB1RE_0LC1RB_1LF0LD_0LE0RF_1RC1LB_1LG1LE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1LB_1RF0RD_0RE0LF_1LC1RB_1RG1RE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat E B D [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20206_08 : ~halts (TM_from_str "1RB1RE_0LC1RC_1LE1LD_1LB0RD_1RF0RG_0LD0RA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat C B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20206_09 : ~halts (TM_from_str "1RB1RE_0LC1RC_1RE1RD_0RB0RG_1LE0LF_1LA1LF_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G D [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20206_10 : ~halts (TM_from_str "1RB1RE_0LC1RC_1RF0RD_0LE---_0RC0LG_1LE1RE_1LA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G F C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_20206_11 : ~halts (TM_from_str "1RB1RE_0LC1RD_0LD1LC_1RA0LB_0RG0RF_0RA0RB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D E [1] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011 d1=111 d1a=11 *)
Lemma sbc7_20206_12 : ~halts (TM_from_str "1RB1RE_0LC1RD_0LD1LC_1RA0LB_0RG1LF_0RA0RB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D E [1] [1] [1] [1] [0;1;1] [1;1;1] [1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=01111 d1=11111 d1a=11 *)
Lemma sbc7_20206_13 : ~halts (TM_from_str "1RB1RE_0LC1RD_0LD1LC_1RA0LB_0RG1RF_0RA0RB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D E [1] [1] [1;1;1] [1] [0;1;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_20206_14 : ~halts (TM_from_str "1RB1RE_0LC1RE_1RA1LD_1LA1LG_0RG0RF_1LG---_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
