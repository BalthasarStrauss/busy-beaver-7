(* SBC7_12824.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12824) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12824_00 : ~halts (TM_from_str "1RB---_0LC0RD_0RD1LC_1RE0LE_1LF1RG_0LG1RC_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_12824_01 : ~halts (TM_from_str "1RB---_0LC0RD_1LD0LB_0RE1LG_1RF1LA_1LC1LE_0LB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_1RD0RB_0LE1RG_1LF1RA_1RC1RE_0RB1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12824_02 : ~halts (TM_from_str "1RB---_0LC0RD_1LF1LA_0LE0RD_0RF0LC_0RG0LD_1LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LD_1RF1RA_0RE0LD_0LF0RC_0LG0RD_1RB1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_12824_03 : ~halts (TM_from_str "1RB---_0LC0RD_1LF1LA_0RE1RF_1LB0RG_0RE1LF_1LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;0;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12824_04 : ~halts (TM_from_str "1RB---_0LC0RD_1RF0LD_0RE1RB_1LB1RG_0RE---_0RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12824_05 : ~halts (TM_from_str "1RB---_0LC0RE_0LF0RD_1LA0LB_1LC0RC_1LG1LE_0RC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LE_0RF0LD_1RA0RB_1RC0LC_1RG1RE_0LC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12824_06 : ~halts (TM_from_str "1RB---_0LC0RE_0RF0LD_0RE1RG_1LB1RC_1LA0RD_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_12824_07 : ~halts (TM_from_str "1RB---_0LC0RE_1RE1LD_1LA0LF_1RG0LA_0RB1LB_1LD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12824_08 : ~halts (TM_from_str "1RB---_0LC0RE_1RE1RD_1LB1RF_0RD0LD_0RB0LG_1RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_12824_09 : ~halts (TM_from_str "1RB---_0LC0RF_0LE1RD_0RE0LC_1RF1LC_0RG0LD_1LB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C A F [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12824_10 : ~halts (TM_from_str "1RB---_0LC0RF_0LG0RD_0RE0LB_1LA0RE_1LC0LA_0RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC0LF_0RG0LD_0LE0RB_1RA0LE_1RC0RA_0LE1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12824_11 : ~halts (TM_from_str "1RB---_0LC0RF_0RF1RD_1LE0RE_1RG1LC_0RG0LD_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12824_12 : ~halts (TM_from_str "1RB---_0LC0RF_0RF1RD_1LE0RF_1RG1LC_0RG0LB_0LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_12824_13 : ~halts (TM_from_str "1RB---_0LC0RF_0RG1RD_1LE0LB_1RB0LD_1RG1RE_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001110 d1=011110 d1a=01 *)
Lemma sbc7_12824_14 : ~halts (TM_from_str "1RB---_0LC0RG_0LF0RD_0RE1LB_1LB1RF_1RA0LD_0RD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C E B [0] [0] [1;0;0] [0] [0;0;1;1;1;0] [0;1;1;1;1;0] [1;0;0;1;0;0] [0;1] [1;1;1;0] 15000%N. Qed.
