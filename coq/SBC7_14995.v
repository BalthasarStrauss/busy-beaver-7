(* SBC7_14995.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14995) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14995_00 : ~halts (TM_from_str "1RB0RF_0RC0RA_0LD0RG_1LE0RG_1RE1RA_0LC1RB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_14995_01 : ~halts (TM_from_str "1RB0RF_0RC0RA_0LD1LG_0LE1LE_1LA1RC_1LD1LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC0LA_0RD1RG_0RE1RE_1RA1LC_1RD1RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [1;1;0;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14995_02 : ~halts (TM_from_str "1RB0RF_0RC0RA_0LD1RG_0LE0RF_1RE1RC_1LC1RE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_14995_03 : ~halts (TM_from_str "1RB0RF_0RC0RA_0RD0LD_1LE1RB_1RA1LG_1RD---_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D D B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_14995_04 : ~halts (TM_from_str "1RB0RF_0RC0RA_0RD0LF_0LE---_0LF0RB_1LG1RB_1LA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B F [0] [1] [1;1;0] [1] [0;1;0;0;1;1] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_14995_05 : ~halts (TM_from_str "1RB0RF_0RC0RA_0RD1RF_1LE---_1LF0RB_1LB0LG_1LE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E F A [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14995_06 : ~halts (TM_from_str "1RB0RF_0RC0RA_1LD1RE_0LE---_1RG0LF_0RC1RD_0RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14995_07 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LC_0LE---_0LF1LE_1RF0LG_0RA1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14995_08 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LC_0LE0RG_0LF1LE_1RC1RB_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14995_09 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LC_0LE1RG_0LF1LE_1RC1RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14995_10 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LC_0LE1RG_0LF1LE_1RC1RB_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14995_11 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LD_1LE0RB_0LF1LE_1RG1RB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14995_12 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LD_1LE1RA_0LF1LE_1RG1RB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14995_13 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LD_1LE1RC_0LF1LE_1RG1RB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14995_14 : ~halts (TM_from_str "1RB0RF_0RC0RA_1RD0LD_1LE1RG_0LF1LE_1RF1RB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
