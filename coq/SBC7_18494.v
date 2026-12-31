(* SBC7_18494.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18494) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18494_00 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RA_1LF1LE_0RA0RA_1RC0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18494_01 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RA_1LF1LE_0RA0RA_1RE0LD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18494_02 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RD_1RB1LE_0RF0LC_0RB0LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18494_03 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RD_1RB1LE_0RF0LC_1RC0LC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18494_04 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RD_1RB1LE_0RF0LE_0LC0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18494_05 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RD_1RB1LE_0RF0LE_1LE0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18494_06 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RD_1RB1LE_0RF1LE_---0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18494_07 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RD_1RB1LE_0RF1LE_0RB0LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18494_08 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RD_1RB1LE_0RF1LE_1LA0LF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_18494_09 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RD_1RB1LE_0RF1LE_1RC0LC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18494_10 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RD_1RB1LE_0RF1LF_0RD0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18494_11 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RD_1RB1LE_0RF1LF_0RF0LC_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18494_12 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RD_1RB1LE_0RF1RG_---0LC_1RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18494_13 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RF_1LD1LE_0RF1RF_1RB0LC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B E [1] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_18494_14 : ~halts (TM_from_str "1RB0LD_1RC0RG_1LA0RF_1LF1LE_0RF1RF_1RB0LC_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B E [0] [1] [1;0] [1] [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
