(* SBC7_20218.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20218) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_20218_00 : ~halts (TM_from_str "1RB1RE_0RC0RC_1RD1RG_1LE0RB_0RC0LF_0LD1LF_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C A [0] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_20218_01 : ~halts (TM_from_str "1RB1RE_0RC0RD_1LD1RA_0LA1RG_0LE0LF_0RC1LD_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20218_02 : ~halts (TM_from_str "1RB1RE_0RC0RD_1RD0RE_1RE1RB_0LE1LF_1LC0LG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20218_03 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1RA_0LA---_0LF0RB_1LB0LG_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20218_04 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1RA_0LA---_0LF0RG_1LE0LB_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20218_05 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1RA_0LA0RB_0LF---_1LG0LB_0LF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20218_06 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1RA_0LA0RG_0LF0RD_1LE0LB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20218_07 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1RG_0LA0RB_0LF---_0LB1RF_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20218_08 : ~halts (TM_from_str "1RB1RE_0RC0RE_1LD1RG_0LA0RB_0LF---_1RD0LB_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20218_09 : ~halts (TM_from_str "1RB1RE_0RC0RE_1RD0LF_1LB0RA_0RD1LF_1LC1RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20218_10 : ~halts (TM_from_str "1RB1RE_0RC0RE_1RD0LG_1LB0RA_0RD1LF_1LC---_1LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20218_11 : ~halts (TM_from_str "1RB1RE_0RC0RE_1RD1RF_0LA1LD_0LD---_0RG1RB_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D F B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=00010 d1=01010 d1a=01 *)
Lemma sbc7_20218_12 : ~halts (TM_from_str "1RB1RE_0RC0RF_0LD0RA_0LA1LE_1LD1RB_---0RG_0RC1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A F [1] [0] [1;1] [0] [0;0;0;1;0] [0;1;0;1;0] [1;1;1;1;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20218_13 : ~halts (TM_from_str "1RB1RE_0RC0RF_0RD0LD_1LE---_1RF1LG_0RB0LE_0LA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A B F [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110101 d1=110100 d1a=- *)
Lemma sbc7_20218_14 : ~halts (TM_from_str "1RB1RE_0RC0RF_1LB0LD_1LE1RA_0LF0LC_1LG0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F E [1] [0] [0;0;1] [0] [1;1;0;1;0;1] [1;1;0;1;0;0] [0;0;1;0;0;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.
