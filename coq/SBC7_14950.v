(* SBC7_14950.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14950) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14950_00 : ~halts (TM_from_str "1RB0RE_1RC0RF_0LD0LD_1RA1LD_0LD1LE_0RC0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14950_01 : ~halts (TM_from_str "1RB0RE_1RC0RF_0LD0LD_1RA1LD_0LF1LC_0RC0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14950_02 : ~halts (TM_from_str "1RB0RE_1RC0RF_0LD0LD_1RA1LD_0RE1LC_0RC0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14950_03 : ~halts (TM_from_str "1RB0RE_1RC0RF_0LD0LD_1RA1LD_1LF1LC_0RC0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14950_04 : ~halts (TM_from_str "1RB0RE_1RC0RF_0LD0LD_1RA1LD_1RE1LC_0RC0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14950_05 : ~halts (TM_from_str "1RB0RE_1RC0RF_0LD0RG_1RA1LD_1RB1LC_1RE0LB_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_14950_06 : ~halts (TM_from_str "1RB0RE_1RC0RF_0LD1RA_1LF1LC_1LC1RG_0RC1LF_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14950_07 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD---_1LA0RE_0RF0LC_1LD1RG_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14950_08 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD---_1LA0RE_0RF0LC_1LD1RG_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14950_09 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD---_1LA0RE_0RF0LF_1LD1RG_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=01100 d1=11100 d1a=1 *)
Lemma sbc7_14950_10 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD0LF_1LE0LD_1LA1LG_0LD0RA_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1LC0LF_1RD0RF_1RE0RD_1RA1RG_0RD0LA_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [1] [0] [1;0;0] [0] [0;1;1;0;0] [1;1;1;0;0] [1;0;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_14950_11 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD0RA_0LF0LA_0LD---_0LG0RC_0RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14950_12 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD0RG_1RG1RE_0RC1LB_---1LC_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14950_13 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD1RA_1LF0LA_0LC---_0RG0LG_0LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_14950_14 : ~halts (TM_from_str "1RB0RE_1RC0RF_1LD1RA_1LF0LA_0LC---_0RG0LG_0LG1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B G [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.
