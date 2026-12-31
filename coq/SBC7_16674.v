(* SBC7_16674.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16674) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16674_00 : ~halts (TM_from_str "1RB1RC_0LA0RG_1LD---_1RF0LE_1LD1RE_1RA0RA_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16674_01 : ~halts (TM_from_str "1RB1RC_0LA0RG_1LD0LB_1RF1LE_1LC0RD_---0RA_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LG_1RD0RB_1LF1RE_1RC0LD_---0LA_1LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A C [0] [0] [1;0] [0] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_16674_02 : ~halts (TM_from_str "1RB1RC_0LA0RG_1LD0LB_1RF1LE_1LC1LC_---0RA_1RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LG_1RD0RB_1LF1RE_1RC1RC_---0LA_1LF0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A C [0] [0] [1;0] [0] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16674_03 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD---_1LD0LE_1RF1RD_0LG0RA_0RF1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16674_04 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD0LD_1LC0LE_1LC1RF_0RA0LG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16674_05 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD0LD_1LC0LE_1LC1RF_0RA0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16674_06 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD0LD_1LC1LE_0RC1RF_0RA0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16674_07 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD0LD_1LC1LE_0RC1RF_0RD0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16674_08 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD0LD_1LC1LE_0RC1RF_1LG0RA_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16674_09 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD0LE_1LC0RA_0RF0LD_1RF1LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_16674_10 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD0LE_1LC0RA_0RF0LD_1RG---_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16674_11 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD0LE_1LC0RA_0RF1LE_1RE0LD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16674_12 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD0LE_1LC0RA_1LF0LD_1RD0LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16674_13 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD0LE_1LC0RA_1LF0LE_1RD0LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_16674_14 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD0LE_1LC0RA_1LG1LF_0RG---_0RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
