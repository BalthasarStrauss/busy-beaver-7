(* SBC7_13438.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13438) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_13438_00 : ~halts (TM_from_str "1RB0LC_0RC1RA_1LD0RG_0LE---_0RA0LF_1LE0RA_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D B [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_13438_01 : ~halts (TM_from_str "1RB0LC_0RC1RA_1LD0RG_0LE---_0RA0LF_1LE0RA_0RD0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D B [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_13438_02 : ~halts (TM_from_str "1RB0LC_0RC1RA_1LD0RG_0LE---_0RA0LF_1LE0RA_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D B [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_13438_03 : ~halts (TM_from_str "1RB0LC_0RC1RA_1LD0RG_0LE---_0RA0LF_1LE0RD_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_13438_04 : ~halts (TM_from_str "1RB0LC_0RC1RA_1LD0RG_0LE---_0RA0LF_1LE0RD_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_13438_05 : ~halts (TM_from_str "1RB0LC_0RC1RA_1LD0RG_0LE---_0RA0LF_1LE0RD_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_13438_06 : ~halts (TM_from_str "1RB0LC_0RC1RA_1LD0RG_0LE---_0RA0LF_1LE0RD_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D B [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_13438_07 : ~halts (TM_from_str "1RB0LC_0RC1RA_1LD0RG_0LE---_0RA0LF_1LE0RD_0RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D B [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=111110 d1=111010 d1a=1 *)
Lemma sbc7_13438_08 : ~halts (TM_from_str "1RB0LC_0RC1RA_1LD1LE_0LA1RC_1RD0LF_0LG0RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;0;0] [0] [1;1;1;1;1;0] [1;1;1;0;1;0] [1;0;0;1;0;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=111001 d1=101001 d1a=- *)
Lemma sbc7_13438_09 : ~halts (TM_from_str "1RB0LC_0RC1RB_0RD0LG_1LE1RA_1LF0RD_0LA---_0LB1RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [1] [0;1;1] [1] [1;1;1;0;0;1] [1;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13438_10 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LC1LD_0LE0LF_1LA0RA_1LD1LG_---1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LB_1RC1RD_0RE0RF_1RA0LA_1RD1RG_---1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13438_11 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LC1LD_0LE0LG_1LF0RA_0LA---_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LB_1RC1RD_0RE0RG_1RF0LA_0RA---_1RD1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13438_12 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LC1LD_0LE1LF_0LF0RA_1RA1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LB_1RC1RD_0RE1RF_0RF0LA_1LA1RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D G [1] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_13438_13 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LC1LD_0LE1LF_1LA0RA_1RA1LG_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1LB_1RC1RD_0RE1RF_1RA0LA_1LA1RG_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D G [1] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_13438_14 : ~halts (TM_from_str "1RB0LC_0RC1RB_1LD0RA_1LE0LG_0LF0RA_0RF1RB_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [1] [0] [1;0] [0] [1;1;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
