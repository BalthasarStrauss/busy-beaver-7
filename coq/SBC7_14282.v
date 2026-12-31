(* SBC7_14282.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14282) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14282_00 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD1RC_1LD1LE_---0LA_1LA1LG_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD1LC_1RD1RE_---0RA_1RA1RG_0LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14282_01 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD1RC_1LD1LE_---0LA_1LA1LG_0RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD1LC_1RD1RE_---0RA_1RA1RG_0LB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14282_02 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD1RC_1LD1LE_---0LA_1LA1LG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD1LC_1RD1RE_---0RA_1RA1RG_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14282_03 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD1RC_1LD1LE_---0LA_1LA1LG_1RB1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD1LC_1RD1RE_---0RA_1RA1RG_1LB1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14282_04 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD1RC_1LD1LE_---0LF_1RB0LG_1LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD1LC_1RD1RE_---0RF_1LB0RG_1RF1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C F A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14282_05 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD1RC_1LD1LE_---1RF_1LA1LG_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD1LC_1RD1RE_---1LF_1RA1RG_0LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14282_06 : ~halts (TM_from_str "1RB0LF_1RC0RA_0RD1RC_1LD1LE_---1RF_1LA1LG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_0LD1LC_1RD1RE_---1LF_1RA1RG_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_14282_07 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD0RB_1RA0LE_1LC1RC_0RG0LG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14282_08 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1LF_1LE1LD_0RA0LA_1RE0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1RF_1RE1RD_0LA0RA_1LE0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14282_09 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1LF_1LE1LD_1RB0LA_0RD0LG_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1RF_1RE1RD_1LB0RA_0LD0RG_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14282_10 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RC_0LB1LE_1LA0LD_1LA0LG_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1LC0LA_1RD1LC_0RB1RE_1RA0RD_1RA0RG_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_14282_11 : ~halts (TM_from_str "1RB0LF_1RC0RA_1LD1RF_1RA0LE_0LD1RC_0RG0RB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;1] [1] [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1011 d1a=- *)
Lemma sbc7_14282_12 : ~halts (TM_from_str "1RB0LF_1RC0RB_0LD0RE_---1RE_1LA0LE_0LG1LE_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E B [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14282_13 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0LC_1LE1RG_1LA1LB_1RG0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B D [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14282_14 : ~halts (TM_from_str "1RB0LF_1RC0RB_0RD0LC_1LE1RG_1LA1RE_1RB0RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B D [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.
