(* SBC7_20351.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20351) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20351_00 : ~halts (TM_from_str "1RB1RG_0LC0RF_0RA1RD_1LE0LB_1RB0LD_1RA0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20351_01 : ~halts (TM_from_str "1RB1RG_0LC0RF_0RA1RD_1LE0LB_1RB0LD_1RA0LD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20351_02 : ~halts (TM_from_str "1RB1RG_0LC0RF_0RE1RD_1LE0LB_1RB0LD_1RA0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20351_03 : ~halts (TM_from_str "1RB1RG_0LC0RF_0RE1RD_1LE0LB_1RB0LD_1RA0LD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20351_04 : ~halts (TM_from_str "1RB1RG_0LC0RF_0RE1RD_1LE0LB_1RB0LD_1RA1LC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1100 d1a=1 *)
Lemma sbc7_20351_05 : ~halts (TM_from_str "1RB1RG_0LC0RF_0RG1RD_1LE0LB_1RB0LD_1RA0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F G [1] [0] [0;1] [0] [1;1;1;0] [1;1;0;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20351_06 : ~halts (TM_from_str "1RB1RG_0LC0RF_0RG1RD_1LE0LB_1RB0LD_1RA0LD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_20351_07 : ~halts (TM_from_str "1RB1RG_0LC0RF_1LD1RC_---0LE_1LA0LC_1RA0RG_0LF1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20351_08 : ~halts (TM_from_str "1RB1RG_0LC0RF_1LD1RC_1RE0LC_1LC0RA_0RE1LD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_20351_09 : ~halts (TM_from_str "1RB1RG_0LC0RF_1LD1RC_1RF0LE_0RD1LB_0LE1RA_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F B [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_20351_10 : ~halts (TM_from_str "1RB1RG_0LC0RG_0LD0LD_1LE1LF_1RD0LB_1LC0RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC0LG_0RD0RD_1RE1RF_1LD0RB_1RC0LA_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20351_11 : ~halts (TM_from_str "1RB1RG_0LC0RG_1LE1RD_0RE1LE_1RF0LC_1LD0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=010111 d1=110111 d1a=1 *)
Lemma sbc7_20351_12 : ~halts (TM_from_str "1RB1RG_0LC1LA_---1LD_0LE0RC_1LF1LB_1RE1RA_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RA_---1RD_0RE0LC_1RF1RB_1LE1LA_1RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G D E [1] [1] [1;0;1] [1] [0;1;0;1;1;1] [1;1;0;1;1;1] [1;0;1;1;0;1] [1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20351_13 : ~halts (TM_from_str "1RB1RG_0LC1LA_---1LD_1RE0LF_0RG1LD_1LA0LB_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0RC1RA_---1RD_1LE0RF_0LG1RD_1RA0RB_1RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20351_14 : ~halts (TM_from_str "1RB1RG_0LC1LA_1RD0LD_0RE0RF_1LB1RC_0LE---_0RE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
