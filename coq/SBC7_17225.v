(* SBC7_17225.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17225) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100100 d1=100101 d1a=101 *)
Lemma sbc7_17225_00 : ~halts (TM_from_str "1RB1RF_1RC1LD_0LB0LB_1RA0LE_1LC0LB_0RG---_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RD_0RB0RB_1LA0RE_1RC0RB_0LG---_1LE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E D [0] [0] [1] [0] [1;0;0;1;0;0] [1;0;0;1;0;1] [1;1;1;1;1;1] [1;0;1] [1;0;0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_17225_01 : ~halts (TM_from_str "1RB1RF_1RC1LD_0LB0RA_0LF0LE_1LC0RF_0RG---_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17225_02 : ~halts (TM_from_str "1RB1RF_1RC1LD_0LB0RA_1RA0LE_1LC1LG_0RD---_0RG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17225_03 : ~halts (TM_from_str "1RB1RF_1RC1LD_0LB0RA_1RA0LE_1LC1LG_0RD---_1RG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17225_04 : ~halts (TM_from_str "1RB1RF_1RC1LD_0LB0RA_1RA0LE_1LC1LG_0RD0RF_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17225_05 : ~halts (TM_from_str "1RB1RF_1RC1LD_0LB0RG_0RA0LE_1LF0RB_1RE0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_17225_06 : ~halts (TM_from_str "1RB1RF_1RC1LD_0LB0RG_1RA0LE_1LC0RF_0RD---_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17225_07 : ~halts (TM_from_str "1RB1RF_1RC1LD_0LD0RE_1RE1LC_0RA0LB_0RC1RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17225_08 : ~halts (TM_from_str "1RB1RF_1RC1LD_0LD0RE_1RE1LC_0RA0LB_0RC1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17225_09 : ~halts (TM_from_str "1RB1RF_1RC1LD_0RD0LG_1LE0RF_0LB0RA_0LB1LC_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RD_0LD0RG_1RE0LF_0RB0LA_0RB1RC_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17225_10 : ~halts (TM_from_str "1RB1RF_1RC1LD_0RD0LG_1LE0RF_0LB1RA_0LB1LC_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RD_0LD0RG_1RE0LF_0RB1LA_0RB1RC_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17225_11 : ~halts (TM_from_str "1RB1RF_1RC1LD_0RD0LG_1LE1LB_0LA0RC_0LB---_0LF0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RD_0LD0RG_1RE1RB_0RA0LC_0RB---_0RF0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17225_12 : ~halts (TM_from_str "1RB1RF_1RC1LD_0RD0RG_0RE0LE_1LA---_1LF0LA_0RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_17225_13 : ~halts (TM_from_str "1RB1RF_1RC1LD_0RD1LF_0LE1LG_1LC0LC_0RB0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC1RD_0LD1RF_0RE1RG_1RC0RC_0LB0RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C F [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17225_14 : ~halts (TM_from_str "1RB1RF_1RC1LD_0RD1RA_0LE0RB_1LF0LG_1RD1LD_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B F [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [1;1;1;0] 15000%N. Qed.
