(* SBC7_15602.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15602) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15602_00 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1RG_1RA0RF_1RD1RB_1LC---_0LE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B E [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_15602_01 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1RG_1RA0RF_1RD1RB_1LC---_1LA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E B [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15602_02 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1RG_1RA1LD_0RG0RF_0LC---_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15602_03 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1RG_1RA1LD_0RG0RF_0LC---_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15602_04 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1RG_1RA1LD_0RG0RF_0LC---_0LG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15602_05 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1RG_1RA1LD_0RG0RF_0LC---_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15602_06 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1RG_1RA1LD_0RG0RF_0LC---_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15602_07 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1RG_1RA1LD_0RG0RF_0LC---_1LE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15602_08 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1RG_1RA1LD_0RG0RF_0LC---_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15602_09 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1RG_1RA1LD_0RG0RF_0LC---_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15602_10 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1RG_1RA1LD_0RG0RF_0LE---_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15602_11 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1RG_1RA1LD_0RG0RF_1LG---_1RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15602_12 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1RG_1RA1LD_0RG1RF_0LC---_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15602_13 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1RG_1RA1LD_0RG1RF_1LD---_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15602_14 : ~halts (TM_from_str "1RB1LC_1LA0RE_0LD1RG_1RA1LD_0RG1RF_1LD---_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.
