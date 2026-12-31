(* SBC7_17167.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17167) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17167_00 : ~halts (TM_from_str "1RB1RF_0RC0RE_0RD1RG_1LA0RG_1LD1RC_0RE0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01011 d1=10111 d1a=101 *)
Lemma sbc7_17167_01 : ~halts (TM_from_str "1RB1RF_0RC0RE_0RD1RG_1LE1LA_1RA1RE_1LD0LF_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A B [0] [1] [0;1;0;0] [1] [0;1;0;1;1] [1;0;1;1;1] [0;0;1;0;0] [1;0;1] [1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_17167_02 : ~halts (TM_from_str "1RB1RF_0RC0RE_1LD0LA_0RD0LE_1LF0LC_0RG1LC_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0LE_1RD0RA_0LD0RE_1RF0RC_0LG1RC_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B E C [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17167_03 : ~halts (TM_from_str "1RB1RF_0RC0RE_1LD1RF_0RB0RD_1LF1RA_0LG---_0LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17167_04 : ~halts (TM_from_str "1RB1RF_0RC0RE_1LD1RG_0RB0RD_1LF1RA_0LG---_0LA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_17167_05 : ~halts (TM_from_str "1RB1RF_0RC0RE_1RD0RB_1LB1RA_0LA1LF_0LE0RG_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D C [0] [1] [1;0;0] [1] [0;0;0;1;1;1] [0;1;0;1;1;1] [1;0;0;1;0;0] [0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17167_06 : ~halts (TM_from_str "1RB1RF_0RC0RF_1LD1RA_0LE---_1LF0LF_0RC0RG_0LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_17167_07 : ~halts (TM_from_str "1RB1RF_0RC0RF_1LD1RA_0LE---_1LG0LF_0RC1RD_1RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [1] [1;0] [1] [1;0;0;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17167_08 : ~halts (TM_from_str "1RB1RF_0RC0RF_1RD0LF_1LE0RA_1RG1LC_0RD1RE_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=00110 d1=10110 d1a=1 *)
Lemma sbc7_17167_09 : ~halts (TM_from_str "1RB1RF_0RC0RG_0LD0RE_1RE1RF_0RF0LF_1LC1RA_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F B [0] [0] [1;0;0] [0] [0;0;1;1;0] [1;0;1;1;0] [1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=100101 d1=111101 d1a=11 *)
Lemma sbc7_17167_10 : ~halts (TM_from_str "1RB1RF_0RC0RG_1LD0RA_0LE---_0LG0LF_0RC0RD_1LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat F G A [0] [0] [0;1] [0] [1;0;0;1;0;1] [1;1;1;1;0;1] [0;1;0;1;0;1] [1;1] [0;0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17167_11 : ~halts (TM_from_str "1RB1RF_0RC0RG_1LD1RA_0LE---_1LB0LF_0RC1RD_0RC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17167_12 : ~halts (TM_from_str "1RB1RF_0RC0RG_1LD1RA_0LE---_1LB0LF_0RC1RD_0RC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_17167_13 : ~halts (TM_from_str "1RB1RF_0RC0RG_1LD1RA_0LE---_1LG0LF_0RC1RD_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17167_14 : ~halts (TM_from_str "1RB1RF_0RC0RG_1LD1RA_0LE---_1RB0LF_0RC0LG_0RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
