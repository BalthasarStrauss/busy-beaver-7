(* SBC7_14523.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14523) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=001110 d1a=- *)
Lemma sbc7_14523_00 : ~halts (TM_from_str "1RB0RA_1RC0RA_1LD1RG_1LE0LD_0LF1LG_0LG---_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A G [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [0;0;1;1;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=001110 d1a=- *)
Lemma sbc7_14523_01 : ~halts (TM_from_str "1RB0RA_1RC0RA_1LD1RG_1LE0LD_1LF1LG_1RG---_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A G [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [0;0;1;1;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_14523_02 : ~halts (TM_from_str "1RB0RA_1RC0RA_1RD---_1LE0LD_1RB0LF_1LG1LD_0RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LA_1LD---_1RE0RD_1LB0RF_1RG1RD_0LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D B [1] [0] [0;1] [0] [0;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [0;1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001111 d1=010111 d1a=- *)
Lemma sbc7_14523_03 : ~halts (TM_from_str "1RB0RA_1RC0RA_1RD1LF_1LE---_0LA0LC_0RG1RF_1LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B G [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;1;0;1;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_14523_04 : ~halts (TM_from_str "1RB0RA_1RC0RB_0RD0LC_1LE1RG_1LF1RE_1RB0LA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F B D [1] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14523_05 : ~halts (TM_from_str "1RB0RA_1RC0RB_1RD1RA_0RE0LD_0LF0LD_1LG---_1RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_14523_06 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD1RG_0RA0LE_1LF1RC_1RA0LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14523_07 : ~halts (TM_from_str "1RB0RA_1RC0RC_1LD1RG_0RA0LE_1LF1RC_1RA1RC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001010 d1=101010 d1a=1 *)
Lemma sbc7_14523_08 : ~halts (TM_from_str "1RB0RA_1RC0RD_0LD1LB_1RG1RE_1LF---_1LG0LC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A D [0] [0] [0;1;0;1] [0] [0;0;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_14523_09 : ~halts (TM_from_str "1RB0RA_1RC0RD_1LD0RE_1RA1LE_0RG0LF_1LD0LC_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A D [1] [0] [1;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_14523_10 : ~halts (TM_from_str "1RB0RA_1RC0RD_1LD0RE_1RA1LE_1RG0LF_1LD0LC_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A D [1] [0] [1;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14523_11 : ~halts (TM_from_str "1RB0RA_1RC0RD_1LD1RF_0LF0LE_1LD0LF_0RB1LG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14523_12 : ~halts (TM_from_str "1RB0RA_1RC0RD_1LD1RF_0LF0LE_1LD0LF_0RB1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14523_13 : ~halts (TM_from_str "1RB0RA_1RC0RD_1LD1RF_0LF1LE_0RE0LC_0RB1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D D F [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_14523_14 : ~halts (TM_from_str "1RB0RA_1RC0RD_1LD1RF_1RA1LE_1RB0LC_0LE1RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A D [1] [0] [1;0;1] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;1;1;0;1] (@nil Sym) [0;1;0;0] 15000%N. Qed.
