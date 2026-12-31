(* SBC7_13686.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13686) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13686_00 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LC1RD_0RG1LE_1RF1RA_---1LA_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_13686_01 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LD0RF_0LE0LC_0RA0LC_1RG---_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13686_02 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LD0RG_1RE0LF_---1LD_1RA1LC_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LF_1RD0LG_1LE0RF_---1RD_1LA1RC_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13686_03 : ~halts (TM_from_str "1RB0LD_0RC1RF_1LD1LE_0LE1RG_0RF1LC_0LA0RF_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0LC1LF_1RD1RE_0RE1LG_0LF1RC_0RA0LF_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13686_04 : ~halts (TM_from_str "1RB0LD_0RC1RF_1RD0LB_0RE0LG_1LF1RA_0LA---_0LC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13686_05 : ~halts (TM_from_str "1RB0LD_0RC1RF_1RD0LB_0RE0LG_1LF1RA_0LA---_0RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13686_06 : ~halts (TM_from_str "1RB0LD_0RC1RF_1RD0LB_0RE1LF_1LF1RA_0LA0RG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A E B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_13686_07 : ~halts (TM_from_str "1RB0LD_0RC1RF_1RD0LB_0RE1LG_1LF1RA_0LA---_0LB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [0] [1] [0;1] [1] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13686_08 : ~halts (TM_from_str "1RB0LD_0RC1RF_1RD0RB_0LE1RG_1LA1RE_0LA---_0RB0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13686_09 : ~halts (TM_from_str "1RB0LD_0RC1RF_1RD0RB_0LE1RG_1LA1RE_0LA---_0RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13686_10 : ~halts (TM_from_str "1RB0LD_0RC1RF_1RD0RB_0LE1RG_1LA1RE_0LA---_0RB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13686_11 : ~halts (TM_from_str "1RB0LD_0RC1RF_1RD0RB_0LE1RG_1LA1RE_0LA---_0RB1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13686_12 : ~halts (TM_from_str "1RB0LD_0RC1RF_1RD0RB_0LE1RG_1LA1RE_0LA---_0RB1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13686_13 : ~halts (TM_from_str "1RB0LD_0RC1RF_1RD0RB_0LE1RG_1LA1RE_0LA---_0RB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_13686_14 : ~halts (TM_from_str "1RB0LD_0RC1RF_1RD0RB_0LE1RG_1LA1RE_0LA---_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.
