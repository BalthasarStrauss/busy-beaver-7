(* SBC7_18772.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18772) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_18772_00 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD1LD_0RE---_1LF1RA_0LA1RD_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G A F [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_18772_01 : ~halts (TM_from_str "1RB0LG_0RC0RF_1RD1RA_0RE---_1LF1LE_0LA1RG_0RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G A F [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_18772_02 : ~halts (TM_from_str "1RB0LG_0RC0RG_0LD---_1LE0RG_0LF0LC_1RF0RD_0RA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18772_03 : ~halts (TM_from_str "1RB0LG_0RC0RG_0RD0RB_1LE1RA_0LF---_0LA---_0LB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18772_04 : ~halts (TM_from_str "1RB0LG_0RC0RG_0RD0RB_1LE1RA_0LF---_0LA0LB_1RE1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_18772_05 : ~halts (TM_from_str "1RB0LG_0RC0RG_0RD1RD_1LE1RA_0LF0RB_0LA---_0LB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G A D [0] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18772_06 : ~halts (TM_from_str "1RB0LG_0RC0RG_0RD1RE_1LE1RA_0LF---_0LA0RB_0LB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18772_07 : ~halts (TM_from_str "1RB0LG_0RC0RG_1LD1RE_0LE0RB_1RG1RF_0LA---_0RC1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_18772_08 : ~halts (TM_from_str "1RB0LG_0RC0RG_1RD1LA_0LE0RA_1LF1RE_0LB0LD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F B [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18772_09 : ~halts (TM_from_str "1RB0LG_0RC1LA_1RD1LE_0RE0RB_1LF0RF_0LC0LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1LD1RE_0LE0LB_1RF0LF_0RC0RB_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18772_10 : ~halts (TM_from_str "1RB0LG_0RC1LA_1RD1LE_0RE1RB_1LF0RF_0LC0LB_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0LC1RA_1LD1RE_0LE1LB_1RF0LF_0RC0RB_---0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_18772_11 : ~halts (TM_from_str "1RB0LG_0RC1LB_0RD1RG_0LE---_1LF1RA_0LA0RC_0RE1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat G G A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18772_12 : ~halts (TM_from_str "1RB0LG_0RC1LC_0LD0RB_1RE0LA_0RF---_1LC1RA_1RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_18772_13 : ~halts (TM_from_str "1RB0LG_0RC1LC_0RD0RB_0LE1RF_1LD0LA_0RB0LA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_18772_14 : ~halts (TM_from_str "1RB0LG_0RC1LC_0RD0RB_0LE1RF_1LD0LA_1RB---_0LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.
