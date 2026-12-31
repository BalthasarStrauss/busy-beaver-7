(* SBC7_18768.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18768) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18768_00 : ~halts (TM_from_str "1RB0LG_0RC0RB_0RD1LE_1LB1RA_0LF---_0LA1RD_0LB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18768_01 : ~halts (TM_from_str "1RB0LG_0RC0RB_0RD1LE_1LB1RA_0LF---_0LA1RD_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101100 d1=100100 d1a=1 *)
Lemma sbc7_18768_02 : ~halts (TM_from_str "1RB0LG_0RC0RB_0RD1RB_1LE1RA_0LF---_0LA1LC_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [1;0;1;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18768_03 : ~halts (TM_from_str "1RB0LG_0RC0RB_0RD1RF_1LE1LA_0LA---_0RD1RE_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G F B [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18768_04 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD1LA_0LE---_1LA0LF_0RF0LD_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LB_1RD1RA_0RE---_1RA0RF_0LF0RD_1RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18768_05 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD1LA_0LE---_1LA0LF_0RF0LD_1LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC0LB_1RD1RA_0RE---_1RA0RF_0LF0RD_1RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18768_06 : ~halts (TM_from_str "1RB0LG_0RC0RB_1LD1RE_0LE0RB_1RG1RF_0LA---_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=010111 d1a=- *)
Lemma sbc7_18768_07 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD1LA_1LE0RA_0LA0LF_0LA---_1LE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;0;1;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=010011 d1=010111 d1a=- *)
Lemma sbc7_18768_08 : ~halts (TM_from_str "1RB0LG_0RC0RB_1RD1LA_1LE0RA_0LA0LF_0LA---_1LE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;1;0;1;1;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18768_09 : ~halts (TM_from_str "1RB0LG_0RC0RC_0RD0RB_1LE1RA_0LF---_0LA---_0LB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18768_10 : ~halts (TM_from_str "1RB0LG_0RC0RC_0RD0RB_1LE1RA_0LF---_0LA0LB_1RE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18768_11 : ~halts (TM_from_str "1RB0LG_0RC0RC_0RD0RB_1LE1RC_1LF0LA_0LE1RE_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18768_12 : ~halts (TM_from_str "1RB0LG_0RC0RC_0RD0RB_1LE1RC_1LF0LA_0LE1RF_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18768_13 : ~halts (TM_from_str "1RB0LG_0RC0RC_0RD1RD_1LE1RA_0LF0RB_0LA---_0LB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18768_14 : ~halts (TM_from_str "1RB0LG_0RC0RC_0RD1RE_1LE1RA_0LF---_0LA0RB_0LB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.
