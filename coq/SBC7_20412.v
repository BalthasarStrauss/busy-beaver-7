(* SBC7_20412.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20412) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20412_00 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD---_1LF0LE_---1LD_1RA0RE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20412_01 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD---_1LF0LE_0RC1LD_1RA0RB_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20412_02 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD---_1LF0LE_0RC1LD_1RA0RD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_20412_03 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD0RA_1LB0LD_0RD0LF_0LD0RA_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0RE_1RD0LA_1RB0RD_0LD0RF_0RD0LA_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_20412_04 : ~halts (TM_from_str "1RB1RG_1RC0LE_1LD0RG_1LG0LE_1LF0LF_0LC---_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [0] [0] [0] [0] [1;0;1;0] [0;0;1;0] [1;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20412_05 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0RC_1LB1RF_0LA1LB_0RC0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20412_06 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0RE_0LE1RG_---1LF_1LC0LE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_20412_07 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD0RG_0LE0RB_1LF1RE_0RE0LA_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20412_08 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1LC_0LE0RF_1RG1LB_---1LE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20412_09 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1LC_0LE1RF_---1LB_---0RA_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20412_10 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1LC_0LE1RF_---1LB_---0RA_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20412_11 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1LC_0LE1RF_---1LB_---1LA_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20412_12 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1LC_0LE1RF_---1LB_1RA1LF_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20412_13 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1LC_0RE1RF_0LE1LB_---0RA_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20412_14 : ~halts (TM_from_str "1RB1RG_1RC0LE_1RD1LC_0RE1RF_0LE1LB_---0RA_1RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.
