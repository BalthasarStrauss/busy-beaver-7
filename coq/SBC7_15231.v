(* SBC7_15231.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15231) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_15231_00 : ~halts (TM_from_str "1RB0RG_1RC0RB_1LD0RA_---0LE_0LF1LE_0RG1RF_0LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_15231_01 : ~halts (TM_from_str "1RB0RG_1RC0RB_1LD0RA_1RB0LE_0RF1LE_0LA0LC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_15231_02 : ~halts (TM_from_str "1RB0RG_1RC0RB_1LD0RA_1RB0LE_0RF1LE_0LD0LC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_15231_03 : ~halts (TM_from_str "1RB0RG_1RC0RB_1LD0RA_1RB0LE_0RG1LF_0RF0LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_15231_04 : ~halts (TM_from_str "1RB0RG_1RC0RB_1LD0RA_1RB0LE_1RG1LF_0RF0LC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_15231_05 : ~halts (TM_from_str "1RB0RG_1RC0RB_1LD1RF_1RB1LE_1RG0LC_0RA0RD_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C B [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15231_06 : ~halts (TM_from_str "1RB0RG_1RC0RC_0LD0LD_1RE1LE_0RG0LF_0LC---_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15231_07 : ~halts (TM_from_str "1RB0RG_1RC0RC_0LD0LD_1RE1LE_0RG0LF_0LC---_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15231_08 : ~halts (TM_from_str "1RB0RG_1RC0RC_0LD0LG_1RE1LE_0RG0LF_0LC---_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15231_09 : ~halts (TM_from_str "1RB0RG_1RC0RC_0LD0RF_1RE1LE_0RG0LF_0LC---_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_15231_10 : ~halts (TM_from_str "1RB0RG_1RC0RC_0LD0RF_1RE1LE_0RG0LF_0LC---_0RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A G [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15231_11 : ~halts (TM_from_str "1RB0RG_1RC0RC_1LD0RD_1LA0RE_1LA0LF_0LE---_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LC_1RD0LD_1RA0LE_1RA0RF_0RE---_1RC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15231_12 : ~halts (TM_from_str "1RB0RG_1RC0RC_1LD1RA_0RB1LE_0LA0RF_0LD1LF_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15231_13 : ~halts (TM_from_str "1RB0RG_1RC0RC_1RD0LE_1LC0RF_1LC0LE_1RA1RA_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15231_14 : ~halts (TM_from_str "1RB0RG_1RC0RC_1RD1RE_0LE0RA_0LA0RF_1LD---_0LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
