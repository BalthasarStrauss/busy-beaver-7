(* SBC7_17218.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17218) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17218_00 : ~halts (TM_from_str "1RB1RF_1RC0LF_1RD---_1LE1LG_0LG0LA_0LD1LC_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RF_1LD---_1RE1RG_0RG0RA_0RD1RC_0RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D B D [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17218_01 : ~halts (TM_from_str "1RB1RF_1RC0LF_1RD---_1LE1LG_0LG0LA_0LD1RC_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RF_1LD---_1RE1RG_0RG0RA_0RD1LC_0RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat G G F [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17218_02 : ~halts (TM_from_str "1RB1RF_1RC0LF_1RD---_1LE1LG_0LG0LA_0LD1RE_0LB0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RF_1LD---_1RE1RG_0RG0RA_0RD1LE_0RB0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat D B D [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17218_03 : ~halts (TM_from_str "1RB1RF_1RC0LF_1RD0RE_1LE1RG_0LG1LA_---1LE_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17218_04 : ~halts (TM_from_str "1RB1RF_1RC0LF_1RD0RG_0RE0RC_1RF1LA_1LE0LA_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17218_05 : ~halts (TM_from_str "1RB1RF_1RC0LF_1RD1LA_1RE1LD_1LB1RG_1RC1LE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17218_06 : ~halts (TM_from_str "1RB1RF_1RC0LF_1RD1LE_1RE1LD_1LB1RG_1RC1LE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17218_07 : ~halts (TM_from_str "1RB1RF_1RC0LF_1RD1RG_0RE0RC_1RF1LA_1LE0LA_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17218_08 : ~halts (TM_from_str "1RB1RF_1RC0LG_0LD1RC_0RB1LE_---1LF_1LG0RA_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RG_0RD1LC_0LB1RE_---1RF_1RG0LA_1RC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B G F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17218_09 : ~halts (TM_from_str "1RB1RF_1RC0LG_0RD---_1LE1RG_1LA0RC_0RD0LF_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_17218_10 : ~halts (TM_from_str "1RB1RF_1RC0LG_0RD0RB_1LE0RA_0LA---_0LB0RC_1LF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C B [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_17218_11 : ~halts (TM_from_str "1RB1RF_1RC0LG_0RD0RB_1LE0RA_0LA0RC_0LB---_1LE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_17218_12 : ~halts (TM_from_str "1RB1RF_1RC0LG_0RD0RB_1LE0RA_0LA0RC_0LB---_1LE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_17218_13 : ~halts (TM_from_str "1RB1RF_1RC0LG_1LD---_0LF0LE_1RA1LF_0LB1LD_1RD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RG_1RD---_0RF0RE_1LA1RF_0RB1RD_1LD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A D F [1] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17218_14 : ~halts (TM_from_str "1RB1RF_1RC0LG_1RD1RF_0LE---_0LA1LE_0RB0RG_0LE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
