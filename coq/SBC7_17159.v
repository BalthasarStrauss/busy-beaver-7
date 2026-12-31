(* SBC7_17159.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17159) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17159_00 : ~halts (TM_from_str "1RB1RF_0RC0LE_1RD1RB_1LE1RA_1LC1LE_0RD0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_17159_01 : ~halts (TM_from_str "1RB1RF_0RC0LF_0LD0RD_1RE0LA_0RF---_1LG1RA_0LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17159_02 : ~halts (TM_from_str "1RB1RF_0RC0LF_0LD0RE_1RE0LB_0RF---_0RG0LF_1LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17159_03 : ~halts (TM_from_str "1RB1RF_0RC0LF_0LD1RA_1RE0LD_1LE0LA_0LD0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17159_04 : ~halts (TM_from_str "1RB1RF_0RC0LF_0RD0RB_1LE1RA_1LA1RF_0LG0LA_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=001110 d1=010110 d1a=- *)
Lemma sbc7_17159_05 : ~halts (TM_from_str "1RB1RF_0RC0LF_0RD0RC_1RE0LA_1LA1RA_---1LG_0LC0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A D B [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17159_06 : ~halts (TM_from_str "1RB1RF_0RC0LF_0RD0RG_1LE1RA_1LA0RB_1LE0LA_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17159_07 : ~halts (TM_from_str "1RB1RF_0RC0LF_0RD1RG_1LE1RA_1LA0RB_1LE0LA_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17159_08 : ~halts (TM_from_str "1RB1RF_0RC0LF_1LB1RD_0RE---_1LF1RA_1LG0LG_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G D A [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17159_09 : ~halts (TM_from_str "1RB1RF_0RC0LF_1LD1RA_0LE---_1RB0LB_0LG0RG_0RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17159_10 : ~halts (TM_from_str "1RB1RF_0RC0LF_1LD1RA_0RE0LA_1RC0LE_0LE0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17159_11 : ~halts (TM_from_str "1RB1RF_0RC0LF_1LD1RB_0LE0LD_1RG0LF_1RC0RE_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RF_1RD1LB_0RE0RD_1LG0RF_1LC0LE_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17159_12 : ~halts (TM_from_str "1RB1RF_0RC0LF_1RD1RD_0RE---_1LF1RA_1LG0LG_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G D A [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17159_13 : ~halts (TM_from_str "1RB1RF_0RC0LG_0LD---_1LE0RE_1RA0LB_1RD0LG_0RF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_17159_14 : ~halts (TM_from_str "1RB1RF_0RC0LG_0LD---_1LE0RE_1RA0LB_1RD0RF_0RF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B A D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
