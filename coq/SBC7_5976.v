(* SBC7_5976.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5976) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_5976_00 : ~halts (TM_from_str "1RB0RE_1LC0RG_0LF1RD_---1LA_0RB0LE_1LA0LF_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_5976_01 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RA0LD_1RE1LF_0LF---_1RA0LB_0RA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=011101 d1a=01 *)
Lemma sbc7_5976_02 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RD0LD_1LE0LF_1RA1LA_1LC---_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;1;1;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=011101 d1a=01 *)
Lemma sbc7_5976_03 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RD0LD_1LE0LF_1RA1LA_1LC---_0RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;1;1;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=011101 d1a=01 *)
Lemma sbc7_5976_04 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RD0LD_1LE1LF_1RA1LA_0RG---_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;1;1;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5976_05 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RE0LD_1LC0LB_0RB1LF_1RB---_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5976_06 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RE0LD_1LC0LD_0RB1LF_1RB---_1RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110 d1=111 d1a=111 *)
Lemma sbc7_5976_07 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RF0LD_1RE1LD_1RA0RC_---0LG_1LB1LE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;1;0] [1;1;1] [1;1;1] [1;1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=101110 d1a=101 *)
Lemma sbc7_5976_08 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RG0LD_1LE0LF_1RA1LA_0RB---_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;1;0] [1;0;1;1;1;0] [1;0;0;1;0;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=011101 d1a=01 *)
Lemma sbc7_5976_09 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RG0LD_1LE0LF_1RA1LA_1LC---_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;1;1;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=011101 d1a=01 *)
Lemma sbc7_5976_10 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RG0LD_1LE0LF_1RA1LA_1LC---_0RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;1;1;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=011101 d1a=01 *)
Lemma sbc7_5976_11 : ~halts (TM_from_str "1RB0RE_1LC0RG_0RG0LD_1LE1LF_1RA1LA_0RG---_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;1;1;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=011101 d1a=01 *)
Lemma sbc7_5976_12 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LA0LD_1LE0LB_1RA0RF_---1LC_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;1;1;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=011101 d1a=01 *)
Lemma sbc7_5976_13 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LA0LD_1LE0LF_1RA1LA_1LC---_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;1;1;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=011101 d1a=01 *)
Lemma sbc7_5976_14 : ~halts (TM_from_str "1RB0RE_1LC0RG_1LA0LD_1LE0LF_1RA1LA_1LC---_0RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;1;1;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.
