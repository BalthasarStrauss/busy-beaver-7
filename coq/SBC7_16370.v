(* SBC7_16370.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16370) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16370_00 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0RB_1RE1RA_0LA1LF_0LE1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16370_01 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0RB_1RE1RA_0LA1RG_0LE1RG_0LG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16370_02 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0RB_1RE1RA_0RF0LA_0LG1RE_0LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16370_03 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0RB_1RE1RA_0RF0LG_0LG1RE_0LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16370_04 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0RB_1RE1RA_1LD0LA_0LG0LC_1RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_16370_05 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0RB_1RE1RA_1LF0LA_0LG1RE_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [1] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16370_06 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0RB_1RE1RA_1LF0LA_0LG1RE_0LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16370_07 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0RB_1RE1RA_1LF0LG_0LG1RE_0LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G D C [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16370_08 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0RB_1RE1RG_0LA0RF_0LE1RG_1RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D C [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_16370_09 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0RB_1RE1RG_0LA1LD_0LE1RG_1RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D C [0] [0] [1;0;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_16370_10 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0RB_1RE1RG_0LA1LF_0LE1RG_1RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G B [1] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16370_11 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0RB_1RE1RG_0LA1LF_0LE1RG_1RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16370_12 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0RD_0RE0RG_1LE1RA_1LG0LG_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_0LD0LD_0LE0LG_1RE1LA_1RG0RG_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16370_13 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0RD_0RE0RG_1LE1RF_1LG0RA_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC---_0LD0LD_0LE0LG_1RE1LF_1RG0LA_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G F [0] [0] [0;1] [0] [1;1;0;0] [1;1;1;1] [0;1;0;1] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_16370_14 : ~halts (TM_from_str "1RB1LF_0RC---_0RD0RG_1LE1RA_0RA0RF_0LG1RE_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G A [1] [0] [0;0;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.
