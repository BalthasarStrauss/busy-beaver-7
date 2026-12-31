(* SBC7_20157.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20157) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20157_00 : ~halts (TM_from_str "1RB1RD_0RC1LG_1LD1RA_0LE0RF_1RB0LF_0RC0LB_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20157_01 : ~halts (TM_from_str "1RB1RD_0RC1LG_1LD1RA_0LE0RF_1RC0LB_---0RB_0LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_20157_02 : ~halts (TM_from_str "1RB1RD_0RC1LG_1LD1RA_0LE0RF_1RC0LB_---0RB_0LA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B A [0] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20157_03 : ~halts (TM_from_str "1RB1RD_0RC1LG_1LD1RA_0LE0RF_1RF0LF_0RC0LB_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20157_04 : ~halts (TM_from_str "1RB1RD_0RC1LG_1LD1RB_0LE0LG_1LF1LC_0LA---_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_0LC1RG_1RD1LB_0RE0RG_1RF1RC_0RA---_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_20157_05 : ~halts (TM_from_str "1RB1RD_0RC1LG_1LD1RF_0LE---_0RG0LF_1RE0LB_0LA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A F [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20157_06 : ~halts (TM_from_str "1RB1RD_0RC1LG_1RD1RE_1LE---_0RG0LF_1RF0LB_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20157_07 : ~halts (TM_from_str "1RB1RD_0RC1LG_1RD1RF_1LE---_1RC1LE_0RG0LB_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011110 d1=011010 d1a=- *)
Lemma sbc7_20157_08 : ~halts (TM_from_str "1RB1RD_0RC1RA_1LD0RB_0LE1RG_1RE0LF_1LC1LC_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [1] [0] [0;0;1] [0] [0;1;1;1;1;0] [0;1;1;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_20157_09 : ~halts (TM_from_str "1RB1RD_0RC1RB_0LD0RA_1LA1RE_1LF0RG_1RC0LE_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B C [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_20157_10 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD0RA_0LE---_0LG0LF_0LB0RC_1RG0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20157_11 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD0RA_0LE---_0LG0LF_0LB0RC_1RG1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_20157_12 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD0RA_0LE---_0LG0LF_0LB0RC_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_20157_13 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD0RA_0LE---_0LG0LF_0LB0RC_1RG1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_20157_14 : ~halts (TM_from_str "1RB1RD_0RC1RB_1LD0RA_0LE---_0RA1LF_0RG0LF_0LB0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
