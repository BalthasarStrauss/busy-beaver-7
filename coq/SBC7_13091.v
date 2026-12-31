(* SBC7_13091.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13091) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_13091_00 : ~halts (TM_from_str "1RB---_1LC0RG_1RC1RD_1RE1LD_1RB0LF_0RA0LB_0RE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [1] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13091_01 : ~halts (TM_from_str "1RB---_1LC0RG_1RD0LD_1RE0LD_0LF0RA_1RA1LD_0RE1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13091_02 : ~halts (TM_from_str "1RB---_1LC0RG_1RD1LD_0LB0RE_0LF1RD_0RA0LC_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LD1RD_0RB0LE_0RF1LD_0LA0RC_1LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13091_03 : ~halts (TM_from_str "1RB---_1LC0RG_1RE0LD_0LB1LF_0LG1RA_0LB0RE_1RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E B [0] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13091_04 : ~halts (TM_from_str "1RB---_1LC0RG_1RF0LD_0RE1RD_0LB0LB_0LD0RA_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13091_05 : ~halts (TM_from_str "1RB---_1LC0RG_1RF0LD_0RE1RD_0LB0LD_0LD0RA_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13091_06 : ~halts (TM_from_str "1RB---_1LC0RG_1RF0LD_0RE1RD_0LB0LD_1LD0RA_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13091_07 : ~halts (TM_from_str "1RB---_1LC0RG_1RF0LD_0RE1RD_0LB0LG_0LB0RA_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13091_08 : ~halts (TM_from_str "1RB---_1LC0RG_1RF0LD_0RE1RD_0LB0LG_0LD0RA_0RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13091_09 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE1RB_---0LB_0LB0RA_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13091_10 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE1RB_---0LB_1LD0RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13091_11 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE1RB_0LB0LB_0LB0RA_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13091_12 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE1RB_0RE0LB_1LD0RA_0RF1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13091_13 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE1RB_0RF0LB_0LB0RA_0LD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13091_14 : ~halts (TM_from_str "1RB---_1LC0RG_1RF1LD_0RE1RB_0RF0LB_1LD0RA_0LD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
