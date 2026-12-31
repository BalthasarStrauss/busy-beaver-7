(* SBC7_13090.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13090) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13090_00 : ~halts (TM_from_str "1RB---_1LC0RG_0LG0LD_0LE0RF_1RF0LF_0RA0LF_1RC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13090_01 : ~halts (TM_from_str "1RB---_1LC0RG_0RE0LD_1LE1RC_1RF0LD_0LD0RA_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13090_02 : ~halts (TM_from_str "1RB---_1LC0RG_0RE0LD_1LE1RC_1RF0LD_1LC0RA_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_13090_03 : ~halts (TM_from_str "1RB---_1LC0RG_0RF0LD_1LE0LE_1RF1RE_1LB1RA_1RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13090_04 : ~halts (TM_from_str "1RB---_1LC0RG_0RF0LD_1LE1LF_0LC0LE_1LA0RE_1RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LF0RD_1RE1RF_0RC0RE_1RA0LE_1LB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13090_05 : ~halts (TM_from_str "1RB---_1LC0RG_0RG0LD_1LE1RC_1RF0LD_1LC0RA_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13090_06 : ~halts (TM_from_str "1RB---_1LC0RG_1LA0LD_1LE0RC_1RF0LD_0LD0RA_0RF0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13090_07 : ~halts (TM_from_str "1RB---_1LC0RG_1LB0LD_0LE0RF_1RF0LF_0RA1RD_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13090_08 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LC_1RE1RF_0RF0RD_0RB0LF_0RD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13090_09 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0RD_1RF1RE_0RB0LE_1RA0RD_0RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D D B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_13090_10 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1RD_1RB0RE_0LF1LE_0LB0RA_1LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD1LD_1LB0LE_0RF1RE_0RB0LA_1RF0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B C [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13090_11 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0LD_0LE0RF_1RF0RC_0RA0LF_1RC1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G A [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13090_12 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1RD_0RB0LD_1RF1RD_0RD0RE_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat D D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13090_13 : ~halts (TM_from_str "1RB---_1LC0RG_1RA1RD_0LD1LE_1RF0LE_0LC0RA_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=101001 d1a=101 *)
Lemma sbc7_13090_14 : ~halts (TM_from_str "1RB---_1LC0RG_1RB1RD_0RA0RE_1LB1LF_1RF0LE_1RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B C [0] [1] [1;0;0] [1] [0;1;1;0;0;1] [1;0;1;0;0;1] [1;0;0;1;0;0] [1;0;1] [1;0;0;1] 15000%N. Qed.
