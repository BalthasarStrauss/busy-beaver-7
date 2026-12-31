(* SBC7_15040.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15040) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15040_00 : ~halts (TM_from_str "1RB0RF_1LC0RF_0RA1LD_1LE1LG_0LB0LD_1RB1LF_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_0LA1RD_1RE1RG_0RB0RD_1LB1RF_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15040_01 : ~halts (TM_from_str "1RB0RF_1LC0RF_1LE0LD_0LC1LG_1LA0LA_0RA0RD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_1RE0RD_0RC1RG_1RA0RA_0LA0LD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D A [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_15040_02 : ~halts (TM_from_str "1RB0RF_1LC0RF_1LE0LD_0RB1RC_0LF0LB_1RA0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_1RE0RD_0LB1LC_0RF0RB_1LA0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D B [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_15040_03 : ~halts (TM_from_str "1RB0RF_1LC0RF_1LF0LD_1LE---_1LB1LB_1RG0LB_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_1RF0RD_1RE---_1RB1RB_1LG0RB_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C E [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15040_04 : ~halts (TM_from_str "1RB0RF_1LC0RF_1RA0LD_0LE0LD_0RB1RB_1RG---_1RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D G B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15040_05 : ~halts (TM_from_str "1RB0RF_1LC0RF_1RA0LD_0LE0LG_1LA---_0LE1RC_1LF1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_1LA0RD_0RE0RG_1RA---_0RE1LC_1RF1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G D [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_15040_06 : ~halts (TM_from_str "1RB0RF_1LC0RF_1RG1LD_1LE0RF_1LF0LB_1RG0LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC0LF_1LG1RD_1RE0LF_1RF0RB_1LG0RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_15040_07 : ~halts (TM_from_str "1RB0RF_1LC0RG_---0LD_1RE1LF_1RA0RD_0LA1RA_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D A B [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_15040_08 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LA1RD_0LG0RE_1LC1RA_0LD---_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_15040_09 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LD0LB_1LE0RB_0RA1RE_0LE---_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_15040_10 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LD0LB_1LE0RB_0RA1RE_0LG---_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_15040_11 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LE0LD_1LC0LB_1RF1LC_0RB---_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_15040_12 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LE0LD_1LC0LD_1RF1LC_0RB---_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_15040_13 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LE0LD_1LC0LD_1RF1LC_0RB---_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15040_14 : ~halts (TM_from_str "1RB0RF_1LC0RG_0LE1LD_1LE---_1RA1LE_0LG1LC_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.
