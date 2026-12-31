(* SBC7_18966.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18966) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18966_00 : ~halts (TM_from_str "1RB0RD_1LC0RG_1LA1RD_0RG0LE_1LG0LF_1LA---_1LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LG_1RA1LD_0LG0RE_1RG0RF_1RA---_1RC0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18966_01 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RB0RD_0RB1LE_0LF---_1LA0LB_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18966_02 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RB0RD_0RB1LE_0LF---_1LA0LF_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18966_03 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RB0RD_0RB1LE_0LF---_1LC0LF_1RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18966_04 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RB1RD_0RB1LE_---0LF_1LC0LB_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18966_05 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RB1RD_0RB1LE_---0LF_1LC0LB_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18966_06 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RB1RD_0RB1LE_---0LF_1LC0LF_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18966_07 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RB1RD_0RB1LE_---0LF_1LC0LF_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18966_08 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RD0LC_0LE0RF_1LA1LC_1RB---_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18966_09 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RD0LC_0LE0RF_1LA1LC_1RB---_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_18966_10 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RD0LD_0LE0RF_1LC0LB_0RA---_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_18966_11 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RD0LD_0LE0RF_1LC0LB_0RA---_1RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_18966_12 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RD0LD_0LE0RF_1LC0LB_0RA---_1RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_18966_13 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RD0LD_0LE0RF_1LC0LE_0RA---_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_18966_14 : ~halts (TM_from_str "1RB0RD_1LC0RG_1RD0LD_0LE0RF_1LC0LE_0RA---_1RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A F [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.
