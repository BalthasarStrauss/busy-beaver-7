(* SBC7_18553.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18553) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18553_00 : ~halts (TM_from_str "1RB0LE_0RC0RC_1LD1RF_1LA1LD_1RC0LD_1RA0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [1] [0] [1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_18553_01 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD---_0RE0RG_0LF0LG_1RG1LD_1LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C G [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18553_02 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD---_1LA0RE_1RF1LG_1RD0RC_0RG0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18553_03 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD0LE_1RE0RG_1LA0LF_1LA1RB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [0;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18553_04 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD0LF_1RE0RG_1LA0LF_1LA1RB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18553_05 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD0LG_1LA0RE_1RC1LF_0RF0LD_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18553_06 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD0LG_1LA0RE_1RC1LF_0RF0LD_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18553_07 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD0RG_1LA0RE_1RC1LF_0RF0LD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18553_08 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD0RG_1LA0RE_1RC1LF_0RF0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18553_09 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD1LG_1LA0RE_1RC1LF_0RF0LD_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18553_10 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD1RA_0LE0RF_1LA1LE_0RB0LG_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_18553_11 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD1RA_0LE0RG_1LG1LF_1LA---_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_18553_12 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD1RA_1LC0RG_1LG1LF_1LA---_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18553_13 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD1RA_1LE0RF_1LA1LE_1RG0RB_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_18553_14 : ~halts (TM_from_str "1RB0LE_0RC0RC_1RD1RG_1LA0RE_1RC1LF_0RF0LD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C D [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
