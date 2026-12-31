(* SBC7_20310.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20310) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20310_00 : ~halts (TM_from_str "1RB1RF_1LC0RA_1RE0LD_1LE1LG_0RA0LG_0RG---_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_1LE0RD_1RE1RG_0LA0RG_0LG---_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20310_01 : ~halts (TM_from_str "1RB1RF_1LC0RB_0RA0LD_1LE1LC_1RB0LD_1RC0RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20310_02 : ~halts (TM_from_str "1RB1RF_1LC0RB_0RA0LD_1LE1LC_1RB0LD_1RC0RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20310_03 : ~halts (TM_from_str "1RB1RF_1LC0RB_0RA0LD_1LE1LC_1RB1RD_1RC1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_20310_04 : ~halts (TM_from_str "1RB1RF_1LC0RB_0RG0LD_1LE1LA_0RA0LC_0LD---_0LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LB_0LG0RD_1RE1RA_0LA0RC_0RD---_0RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20310_05 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RA0RD_0LE1LD_0LB1LE_1RG---_1RC1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20310_06 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RG0LD_1LE0LB_1RA0LD_0LG---_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20310_07 : ~halts (TM_from_str "1RB1RF_1LC0RC_0RG0LD_1LE0LD_1RA0LD_0LG---_0LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20310_08 : ~halts (TM_from_str "1RB1RF_1LC0RC_1LD0LC_1RE1LC_---0RA_0LC0RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20310_09 : ~halts (TM_from_str "1RB1RF_1LC0RC_1LD0LC_1RE1LC_---0RA_1RA0RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_20310_10 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB1LG_0LF0RA_0LB1LF_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_1LE0RD_1RB1RG_0RF0LA_0RB1RF_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_20310_11 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE0LD_1LB1RF_1RG0RA_0LB0LG_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LC_1LE0RD_1RB1LF_1LG0LA_0RB0RG_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [1;0;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20310_12 : ~halts (TM_from_str "1RB1RF_1LC0RC_1RE1LD_1LC0LD_0LG0RA_---0RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C A G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_20310_13 : ~halts (TM_from_str "1RB1RF_1LC0RD_0LG0LD_1RA1LE_0RF---_0RB0LB_1LF0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_20310_14 : ~halts (TM_from_str "1RB1RF_1LC0RD_1LA0LB_0RA0RE_1RD0RG_0LC1LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A D E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
