(* SBC7_16369.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16369) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16369_00 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0LB_1LE0RG_1RE0RF_1LG0LB_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_0LD0RB_1RE0LG_1LE0LF_1RG0RB_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_16369_01 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0LE_1LE1RA_0RA0LD_0LG0RE_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [1] [1] [0;0;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_16369_02 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0LE_1LE1RA_0RA1LE_0LG1RC_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [1] [1] [0;0;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_16369_03 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0LE_1LE1RA_0RA1RG_0LG1RC_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [1] [1] [0;0;1] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_16369_04 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0LG_1LE1RB_1RF0RG_0LG0RE_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_0LD0RG_1RE1LB_1LF0LG_0RG0LE_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E G A [0] [0] [1;0] [0] [1;0;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16369_05 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0RB_1LE1RA_0RA---_0LG1RF_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16369_06 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0RB_1LE1RA_0RA0RF_0LG1RE_0LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16369_07 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0RB_1LE1RA_0RA1LF_0LG1RF_0LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16369_08 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0RB_1LE1RA_0RA1RF_0LG1RE_1RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16369_09 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0RB_1RE1RA_0LA0LF_0LE1RG_0LA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D C [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16369_10 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0RB_1RE1RA_0LA0LG_0LE0RE_1LF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16369_11 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0RB_1RE1RA_0LA0RF_0LE0RG_1LF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16369_12 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0RB_1RE1RA_0LA0RF_0LE1RG_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D C [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16369_13 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0RB_1RE1RA_0LA0RG_0LE1RG_0LE0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16369_14 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0RB_1RE1RA_0LA1LF_0LE0RG_1LF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.
