(* SBC7_16661.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16661) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16661_00 : ~halts (TM_from_str "1RB1RC_0LA0LD_1LD---_0LG0RE_0RB1RF_1LB1RA_1RE0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [0] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16661_01 : ~halts (TM_from_str "1RB1RC_0LA0LD_1RD0RB_1LE0RA_1LF1LC_1RA1LG_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16661_02 : ~halts (TM_from_str "1RB1RC_0LA0LD_1RD1RE_1LE0RA_1RC0LF_---0LG_1LE1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16661_03 : ~halts (TM_from_str "1RB1RC_0LA0LD_1RD1RE_1LE0RA_1RC0LF_---0LG_1LE1RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16661_04 : ~halts (TM_from_str "1RB1RC_0LA0LD_1RD1RF_0LE0RA_1LF1RE_1RC0LG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16661_05 : ~halts (TM_from_str "1RB1RC_0LA0LD_1RD1RF_0LE0RA_1LF1RE_1RC1LG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D B [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16661_06 : ~halts (TM_from_str "1RB1RC_0LA0LD_1RD1RG_1LE0RA_1RC1RF_---1LG_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A B [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_16661_07 : ~halts (TM_from_str "1RB1RC_0LA0LE_0RD---_1LE0RF_0LF1RF_1RA0LG_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A C [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16661_08 : ~halts (TM_from_str "1RB1RC_0LA0LE_0RD1RE_1LE1RA_0LF0RG_0RB0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16661_09 : ~halts (TM_from_str "1RB1RC_0LA0LE_0RD1RE_1LE1RA_0LF0RG_1RB0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16661_10 : ~halts (TM_from_str "1RB1RC_0LA0LE_0RD1RE_1LE1RF_0LF0RG_1RB0LC_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16661_11 : ~halts (TM_from_str "1RB1RC_0LA0LE_1RD1RC_1LB0RC_1LG1LF_0RD---_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RE_1LD1LC_1RB0LC_1RG1RF_0LD---_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1001 d1=1111 d1a=- *)
Lemma sbc7_16661_12 : ~halts (TM_from_str "1RB1RC_0LA0LF_0RD---_1RE0RG_1LB1RG_1LD1RF_1RA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B C G [1] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16661_13 : ~halts (TM_from_str "1RB1RC_0LA0LF_0RD0LC_1LE1RF_1LA0RC_0RE1RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16661_14 : ~halts (TM_from_str "1RB1RC_0LA0LF_0RD0LC_1LE1RF_1LA0RG_0RE1RC_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
