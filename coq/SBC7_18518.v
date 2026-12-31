(* SBC7_18518.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 18518) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_18518_00 : ~halts (TM_from_str "1RB0LE_0RC---_0LD1LG_1LE1RG_1RF1LC_1RD0RF_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F E [1] [0] [0;1;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18518_01 : ~halts (TM_from_str "1RB0LE_0RC---_0LD1LG_1RE0LA_0RF0LE_1LC1RA_0RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18518_02 : ~halts (TM_from_str "1RB0LE_0RC---_0LD1RF_1RE0LA_0RF0LE_1LG1RA_0LD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [0] [1] [0;0;1] [1] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18518_03 : ~halts (TM_from_str "1RB0LE_0RC---_0LD1RF_1RE0LA_0RF1LC_1LG1RA_0LD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [0] [1] [0;0;1] [1] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18518_04 : ~halts (TM_from_str "1RB0LE_0RC---_0LD1RF_1RE0LA_0RF1LG_1LG1RA_0LD0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [0] [1] [0;0;1] [1] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18518_05 : ~halts (TM_from_str "1RB0LE_0RC---_0LD1RG_1RE0LA_0RF0LE_1LC1RA_0LG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G A [0] [1] [0;0;1] [1] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_18518_06 : ~halts (TM_from_str "1RB0LE_0RC---_0LD1RG_1RE0LA_0RF0LE_1LC1RA_0LG0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E G A [0] [1] [0;0;1] [1] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_18518_07 : ~halts (TM_from_str "1RB0LE_0RC---_0RD0RB_1LE1RA_1RE1LF_0LG0LG_0LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [1] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_18518_08 : ~halts (TM_from_str "1RB0LE_0RC---_0RD0RB_1LE1RA_1RE1LF_0LG0LG_0LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [1] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_18518_09 : ~halts (TM_from_str "1RB0LE_0RC---_0RD0RB_1LE1RA_1RE1LF_0LG0LG_0LA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [1] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_18518_10 : ~halts (TM_from_str "1RB0LE_0RC---_0RD0RB_1LE1RA_1RE1LF_0LG0RE_0LA0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [1] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_18518_11 : ~halts (TM_from_str "1RB0LE_0RC---_0RD0RB_1LE1RA_1RE1LF_0LG0RE_0LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [1] [1] [0;0;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18518_12 : ~halts (TM_from_str "1RB0LE_0RC---_0RD1RE_1LB0LA_1RF0LC_1LD0RG_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_18518_13 : ~halts (TM_from_str "1RB0LE_0RC---_0RD1RE_1RE0LA_1RF0LC_1LD0RG_0RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E G [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_18518_14 : ~halts (TM_from_str "1RB0LE_0RC---_1LD0RE_1RA0RB_1RD1LF_1RC0LG_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
