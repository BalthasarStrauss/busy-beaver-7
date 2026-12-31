(* SBC7_20139.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20139) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_20139_00 : ~halts (TM_from_str "1RB1RD_0RC---_1RD0RG_0LE0LG_1LG1LF_1LD1LB_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC---_1LD0LG_0RE0RG_1RG1RF_1RD1RB_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A D [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20139_01 : ~halts (TM_from_str "1RB1RD_0RC---_1RD0RG_1LE0RE_1RC0LF_0LA0LF_0LG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20139_02 : ~halts (TM_from_str "1RB1RD_0RC---_1RD0RG_1LE0RF_0LA0LE_1RC0LD_0LG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20139_03 : ~halts (TM_from_str "1RB1RD_0RC---_1RD0RG_1LE0RF_0LA0LE_1RC0LE_0LG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20139_04 : ~halts (TM_from_str "1RB1RD_0RC0LA_1LD1RF_0LE---_0LA1LE_0RG1RB_0RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20139_05 : ~halts (TM_from_str "1RB1RD_0RC0LB_0LD1RF_1LE0RB_0LA1LF_0RD1RG_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20139_06 : ~halts (TM_from_str "1RB1RD_0RC0LB_0LD1RF_1LE0RB_0LA1LF_0RD1RG_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D C [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1000 d1a=- *)
Lemma sbc7_20139_07 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD1RA_0LE0RG_1LB1LF_0LC0RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0100 d1a=- *)
Lemma sbc7_20139_08 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD1RA_0LE0RG_1LB1LF_0RB0RB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_20139_09 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD1RA_0LE0RG_1RF1LF_1RC0RB_---0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [1] [1] [0;1] [1] [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_20139_10 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD1RA_0LE1RG_---1LF_0LA0RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_20139_11 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD1RA_0LE1RG_---1LF_0LA0RB_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_20139_12 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD1RA_0LE1RG_0RA1LF_0LA0RB_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_20139_13 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD1RA_0LE1RG_1RB1LF_0LA0RB_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_20139_14 : ~halts (TM_from_str "1RB1RD_0RC0LC_1LD1RA_0LE1RG_1RE1LF_0LE0RB_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.
