(* SBC7_20373.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20373) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20373_00 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD0RA_0LE0LE_1LF0LC_1RC0LE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20373_01 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD0RA_1RE0LC_0LE1LF_1RC0LD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_20373_02 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD1RA_0LE0LA_0LF0LF_1RC0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20373_03 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD1RA_0LE0LA_1RD0LF_1RC0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20373_04 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD1RA_0LE0LA_1RG0LF_1RC0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20373_05 : ~halts (TM_from_str "1RB1RG_0RC0RB_1LD1RA_0LE1RC_1RD0LF_1LE0LB_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20373_06 : ~halts (TM_from_str "1RB1RG_0RC0RB_1RD1RA_1LE1RF_0RD1LF_0LA0LE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20373_07 : ~halts (TM_from_str "1RB1RG_0RC0RB_1RD1RA_1LE1RF_0RD1LF_0LA0LE_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_20373_08 : ~halts (TM_from_str "1RB1RG_0RC0RC_0LD0RE_1LE---_1RA0LF_0LB1RD_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G A [0] [1] [1] [1] [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20373_09 : ~halts (TM_from_str "1RB1RG_0RC0RC_0LD0RF_0LE1LD_1RE1RC_---0RA_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20373_10 : ~halts (TM_from_str "1RB1RG_0RC0RC_0LD0RF_0LE1LD_1RE1RC_---0RA_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=1 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20373_11 : ~halts (TM_from_str "1RB1RG_0RC0RC_1LD---_0LD1LE_1LF0RF_1RA0RD_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 1%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_20373_12 : ~halts (TM_from_str "1RB1RG_0RC0RC_1LD0RF_1LE1RG_1RD0LF_0LB0LC_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G C [1] [1] [1;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;1;1;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20373_13 : ~halts (TM_from_str "1RB1RG_0RC0RD_0LD1LC_0RE1LF_0LF0RA_1RE0LA_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20373_14 : ~halts (TM_from_str "1RB1RG_0RC0RD_1LD---_0LD1LE_1LF0LD_1RA0RD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
