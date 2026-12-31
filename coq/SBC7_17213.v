(* SBC7_17213.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17213) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17213_00 : ~halts (TM_from_str "1RB1RF_1RC0LA_1RD1LE_1RE0RC_0RF0LB_1LB1RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17213_01 : ~halts (TM_from_str "1RB1RF_1RC0LA_1RD1RG_0RE0RC_1RF1LE_1LE0LB_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17213_02 : ~halts (TM_from_str "1RB1RF_1RC0LB_0LD1RE_0LA1LD_---1LA_0RB0RG_1RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=1100 d1=1101 d1a=- *)
Lemma sbc7_17213_03 : ~halts (TM_from_str "1RB1RF_1RC0LB_0RD1LG_1LE0RE_0RA1LE_1RD0LC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E E F [1] [0] [0;1] [0] [1;1;0;0] [1;1;0;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=111 d1a=- *)
Lemma sbc7_17213_04 : ~halts (TM_from_str "1RB1RF_1RC0LB_1LD---_1RA1LE_1RF0LF_0RA0RG_1LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A G [1] [0] [1] [0] [1;1;0] [1;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17213_05 : ~halts (TM_from_str "1RB1RF_1RC0LB_1RD---_1LE0RG_0LG0RA_0RD1RE_0RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat F F G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17213_06 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD0LA_1LA0RE_1RF---_1LG0RG_0RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17213_07 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD0RA_1LF1RE_1LF1RA_1RE1LG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17213_08 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD0RA_1LG0RE_1LF0LC_1LD---_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17213_09 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD0RA_1LG0RE_1LF0LD_0LE---_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17213_10 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD0RA_1LG0RE_1LF0RB_1LE---_1RG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10110 d1=10100 d1a=- *)
Lemma sbc7_17213_11 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD0RG_0RA0LE_1LD0RB_1LB---_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [0;1;0;0] [0] [1;0;1;1;0] [1;0;1;0;0] [0;1;1;0;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10110 d1=10100 d1a=- *)
Lemma sbc7_17213_12 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD0RG_0RA0LE_1LD0RB_1LB---_1RD1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [0;1;0;0] [0] [1;0;1;1;0] [1;0;1;0;0] [0;1;1;0;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10110 d1=10100 d1a=- *)
Lemma sbc7_17213_13 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD0RG_0RA0LE_1LD0RB_1LB---_1RD1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [0] [0;1;0;0] [0] [1;0;1;1;0] [1;0;1;0;0] [0;1;1;0;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17213_14 : ~halts (TM_from_str "1RB1RF_1RC0LC_0LD1RC_1RF1LE_1LF0RA_0RB1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1LC0RC_0RD1LC_1LF1RE_1RF0LA_0LB1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
