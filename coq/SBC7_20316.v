(* SBC7_20316.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20316) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_20316_00 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RC0LD_1LE1LC_1RA0LG_1RB---_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_20316_01 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RC0LD_1LE1LC_1RA0LG_1RB---_1LC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_20316_02 : ~halts (TM_from_str "1RB1RF_1LC0RE_1RC0LD_1LE1LC_1RA1RG_1RB---_0LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_20316_03 : ~halts (TM_from_str "1RB1RF_1LC0RF_---0LD_1LE0LG_1RA0LB_1RF0RE_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_20316_04 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LD0LC_1LE1RD_0RA0LB_1RG---_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [0] [0] [1;0] [0] [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20316_05 : ~halts (TM_from_str "1RB1RF_1LC0RF_0LD1LC_1RE0LB_0RB1RA_0LG1LD_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LF_0RD1RC_1LE0RB_0LB1LA_0RG1RD_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C D [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20316_06 : ~halts (TM_from_str "1RB1RF_1LC0RF_0RA0LD_1LE---_1RB1LC_0LC1LG_0LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LF_0LA0RD_1RE---_1LB1RC_0RC1RG_0RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20316_07 : ~halts (TM_from_str "1RB1RF_1LC0RF_1LD0LB_1RE0LG_1RA1LE_0RD0RA_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1001 d1a=- *)
Lemma sbc7_20316_08 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RA0LD_0RE1LE_0LB1RC_0RG---_1LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A G [0] [1] [1;0] [1] [1;0;1;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_20316_09 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RC0LD_1LE1LC_1RB1RA_1RE0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20316_10 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RE0LD_1LB0LG_1RA1LE_0RC0RA_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20316_11 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RE0LD_1LB0LG_1RA1LE_0RC0RA_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20316_12 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RE0LD_1LB1LG_1RA1LE_0RC0RA_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20316_13 : ~halts (TM_from_str "1RB1RF_1LC0RF_1RE0LD_1LB1LG_1RA1LE_0RC0RA_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20316_14 : ~halts (TM_from_str "1RB1RF_1LC0RG_0LE0LD_0LB0RF_1RE0RF_1LC1RD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.
