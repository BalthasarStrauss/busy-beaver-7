(* SBC7_17111.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17111) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_17111_00 : ~halts (TM_from_str "1RB1RE_1RC1RB_0LD0RD_1LF0RE_1LC0RG_1LA0LD_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17111_01 : ~halts (TM_from_str "1RB1RE_1RC1RB_1LD0RA_0LA1LA_1RG0LF_---1LD_0LE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17111_02 : ~halts (TM_from_str "1RB1RE_1RC1RB_1LD0RF_0LA1LA_1RE0LF_0RD0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17111_03 : ~halts (TM_from_str "1RB1RE_1RC1RB_1LD0RG_1LA0LE_0LD0RF_0LC---_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17111_04 : ~halts (TM_from_str "1RB1RE_1RC1RB_1LD1LA_1LA1LE_---0RF_0RG0LC_0LA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17111_05 : ~halts (TM_from_str "1RB1RE_1RC1RC_0LD---_1LE0RE_0RF0LE_1LC1RG_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D F A [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17111_06 : ~halts (TM_from_str "1RB1RE_1RC1RC_0LD0RG_1RG0LE_0RC1LF_0LE0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_17111_07 : ~halts (TM_from_str "1RB1RE_1RC1RC_0LD1RE_1RA0LC_1LD1RF_0RD0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C C F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_17111_08 : ~halts (TM_from_str "1RB1RE_1RC1RC_0RD1RG_1LE0LA_0LF0LG_0LA0RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C A [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_17111_09 : ~halts (TM_from_str "1RB1RE_1RC1RC_0RD1RG_1LE1LA_0LF0LG_0LA0RD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C A [0] [1] [1;1;0] [1] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17111_10 : ~halts (TM_from_str "1RB1RE_1RC1RD_0RD---_0LE0RA_1LF0RC_1RD0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F A D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17111_11 : ~halts (TM_from_str "1RB1RE_1RC1RD_0RD0LD_1LE1RF_0LB0RC_0RE1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_17111_12 : ~halts (TM_from_str "1RB1RE_1RC1RD_1LD0RE_0RB0LE_0RF1LF_0LA0LG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_17111_13 : ~halts (TM_from_str "1RB1RE_1RC1RE_1LD0RF_1LA0LB_0LF0RA_1RG0LC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B G [0] [1] [0;1;0] [1] [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_17111_14 : ~halts (TM_from_str "1RB1RE_1RC1RF_1RD0RB_1LA0LE_1RE1LD_0RG1LG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B F [1] [0] [0;1;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [1;0;1;0] 15000%N. Qed.
