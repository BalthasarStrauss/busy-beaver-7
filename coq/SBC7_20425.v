(* SBC7_20425.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20425) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20425_00 : ~halts (TM_from_str "1RB1RG_1RC1RB_0LD0RA_0RF1RE_1LF0LC_1RC0LE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_20425_01 : ~halts (TM_from_str "1RB1RG_1RC1RC_0LD0RA_1LF1RE_0RC0LD_1RA0LE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20425_02 : ~halts (TM_from_str "1RB1RG_1RC1RC_0LD1RA_1LF0LE_---1LD_1RA0RE_1LB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20425_03 : ~halts (TM_from_str "1RB1RG_1RC1RD_0RD---_0LE1LF_0LB1LE_0RA0RF_0RF0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20425_04 : ~halts (TM_from_str "1RB1RG_1RC1RD_0RD0LD_1LE1LF_0LB0RC_0RA---_0RE0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20425_05 : ~halts (TM_from_str "1RB1RG_1RC1RD_0RD0RA_1LE0LB_1LB0RF_0RA0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20425_06 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LB---_0LE1LE_1LF0LD_1RA0RD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20425_07 : ~halts (TM_from_str "1RB1RG_1RC1RD_1LD0RA_0RC1LE_0RE0LF_1LB1LE_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [1] [0] [0;0] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001011 d1=011011 d1a=- *)
Lemma sbc7_20425_08 : ~halts (TM_from_str "1RB1RG_1RC1RE_0RD0RB_1RE0RA_1LF0LE_0LA0LE_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B C [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20425_09 : ~halts (TM_from_str "1RB1RG_1RC1RE_1LD---_1LF0LE_0LD1LD_1RA0RE_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F G A [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20425_10 : ~halts (TM_from_str "1RB1RG_1RC1RE_1LD0LC_1RF0RE_0RA0LF_1LC0RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D D A [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20425_11 : ~halts (TM_from_str "1RB1RG_1RC1RF_0LD---_1RB0LE_1LD1RE_1RG0RA_0RD0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_20425_12 : ~halts (TM_from_str "1RB1RG_1RC1RF_0LD0LG_1LG1LE_1RA1LF_0RG---_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [1] [0] [1;0;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20425_13 : ~halts (TM_from_str "1RB1RG_1RC1RF_0LD0RA_0RB1RE_1LF0LC_1RC0LE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_20425_14 : ~halts (TM_from_str "1RB1RG_1RC1RF_0LD0RA_0RB1RE_1LF0LC_1RC0LE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
