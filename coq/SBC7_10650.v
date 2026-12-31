(* SBC7_10650.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10650) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_10650_00 : ~halts (TM_from_str "1RB1RB_0RC0RB_0LD0RA_1RE---_1LF0LC_0LG0LE_1RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001111 d1=001101 d1a=0011 *)
Lemma sbc7_10650_01 : ~halts (TM_from_str "1RB1RB_0RC0RB_0RD0RG_0LE0LC_1RF---_1LG0LD_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001111 d1=001101 d1a=0011 *)
Lemma sbc7_10650_02 : ~halts (TM_from_str "1RB1RB_0RC0RB_0RD0RG_1LE0LC_0LF---_1LG0LD_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001111 d1=001101 d1a=0011 *)
Lemma sbc7_10650_03 : ~halts (TM_from_str "1RB1RB_0RC0RB_0RD0RG_1LE0LC_0LF---_1LG0LD_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D G B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] [0;0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10650_04 : ~halts (TM_from_str "1RB1RB_0RC0RB_0RD1LE_1LB1RA_0LF---_0LG1RD_1RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=0110 d1a=01 *)
Lemma sbc7_10650_05 : ~halts (TM_from_str "1RB1RB_0RC0RB_1LD0RA_0LE---_1LF0LC_0LG0LE_1RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_10650_06 : ~halts (TM_from_str "1RB1RB_0RC0RB_1LD0RA_0LE---_1LF0LC_0LG0LE_1RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_10650_07 : ~halts (TM_from_str "1RB1RB_0RC0RB_1LD0RA_0LE---_1RF0LC_0LG0LE_1RB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_10650_08 : ~halts (TM_from_str "1RB1RB_0RC0RB_1LD0RA_1RE---_1RB1LF_0LE0LG_1LF0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_10650_09 : ~halts (TM_from_str "1RB1RB_0RC0RB_1LD0RA_1RE---_1RB1LF_0LE0LG_1RF0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [1;1;0;0] [0;1;0;1] [1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_10650_10 : ~halts (TM_from_str "1RB1RB_0RC0RB_1LD0RF_1LE0LF_1RC0LC_0LG0RA_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10650_11 : ~halts (TM_from_str "1RB1RB_0RC0RB_1LD1RB_0LE---_1RB1LF_0LG0RA_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LB_1RD1LB_0RE---_1LB1RF_0RG0LA_1RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10650_12 : ~halts (TM_from_str "1RB1RB_0RC0RB_1RD0LE_1LC0RG_0LF0RA_1LC0LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=011001 d1a=- *)
Lemma sbc7_10650_13 : ~halts (TM_from_str "1RB1RB_0RC0RB_1RD1RE_0LE0RG_1LC1LF_0RC0LD_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10650_14 : ~halts (TM_from_str "1RB1RB_0RC0RC_0LD0RG_1RE0LE_0RF0LE_1LC0LG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
