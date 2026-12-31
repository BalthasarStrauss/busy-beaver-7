(* SBC7_12305.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12305) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_12305_00 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LD0RA_0LE---_1LG1LF_0RF0LC_0RC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=0110 d1a=- *)
Lemma sbc7_12305_01 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LD0RA_0LE0LF_0RF1LE_1RB0LC_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12305_02 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LD0RF_1LE1LD_1RC0LF_0RC1RA_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C A (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_12305_03 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LD1RA_0LE---_1LB0LF_0RC1LD_0RC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12305_04 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LD1RA_0LE---_1RG0LF_0RC0LG_0RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=00 qR=11 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12305_05 : ~halts (TM_from_str "1RB1RG_0RC0RG_1LD1RA_0LE1RC_1RD0LF_1LE0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0;0] [1;1] [1;0] [1;1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_12305_06 : ~halts (TM_from_str "1RB1RG_0RC0RG_1RD0LG_1RE---_1LF1RA_0RD0LC_0LF1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_12305_07 : ~halts (TM_from_str "1RB1RG_0RC0RG_1RD1LF_1RE0LG_1LF1RA_0RD0LC_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12305_08 : ~halts (TM_from_str "1RB1RG_0RC1LA_0LD---_0LE0RF_1RF1LD_0RA0LA_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12305_09 : ~halts (TM_from_str "1RB1RG_0RC1LA_0LD---_0LE0RF_1RF1LD_0RA0LA_0RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12305_10 : ~halts (TM_from_str "1RB1RG_0RC1LA_0LD---_0LE0RF_1RF1LD_0RA0LA_0RD1LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12305_11 : ~halts (TM_from_str "1RB1RG_0RC1LA_0LD---_0LE0RF_1RF1LD_0RA0LA_0RD1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12305_12 : ~halts (TM_from_str "1RB1RG_0RC1LA_0LD---_0LE0RF_1RF1LD_0RA0LA_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12305_13 : ~halts (TM_from_str "1RB1RG_0RC1LA_0LD---_0LE0RF_1RF1LD_0RA0LA_0RD1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12305_14 : ~halts (TM_from_str "1RB1RG_0RC1LA_0LD---_0LE0RF_1RF1LD_0RA1LA_0RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
