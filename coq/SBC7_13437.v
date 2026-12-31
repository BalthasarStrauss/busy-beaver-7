(* SBC7_13437.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13437) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13437_00 : ~halts (TM_from_str "1RB0LC_0RC1LG_0RD0LA_1LE1RF_1LF---_1RA0LD_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C A [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13437_01 : ~halts (TM_from_str "1RB0LC_0RC1LG_0RD1RG_1LE1RA_0LF0RB_0LA1RD_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D C [0] [0] [1;0;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_13437_02 : ~halts (TM_from_str "1RB0LC_0RC1LG_1LD0RA_0LE0RB_1LF1LE_0RC1RF_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_13437_03 : ~halts (TM_from_str "1RB0LC_0RC1LG_1LD0RF_1LE1RA_0LA0LD_1RB1RC_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC1RG_1RD0LF_1RE1LA_0RA0RD_1LB1LC_---0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [1] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13437_04 : ~halts (TM_from_str "1RB0LC_0RC1LG_1LD1RE_0LE0RA_1RB0RF_0LC0RB_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13437_05 : ~halts (TM_from_str "1RB0LC_0RC1LG_1LD1RE_0LE0RB_1RB0RF_0LC---_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13437_06 : ~halts (TM_from_str "1RB0LC_0RC1LG_1LD1RE_0LE0RB_1RB0RF_1LG---_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=100110 d1a=1 *)
Lemma sbc7_13437_07 : ~halts (TM_from_str "1RB0LC_0RC1LG_1RD0LB_1LE1RA_---1LF_0LA---_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [1;1;0] [0] [0;0;0;1;1;0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_13437_08 : ~halts (TM_from_str "1RB0LC_0RC1LG_1RD0RE_0LC---_1LF1RG_1LA0RB_0RF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C F [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_13437_09 : ~halts (TM_from_str "1RB0LC_0RC1RA_1LD0RG_0LE---_0RA0LF_1LE0RA_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_13437_10 : ~halts (TM_from_str "1RB0LC_0RC1RA_1LD0RG_0LE---_0RA0LF_1LE0RA_0RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_13437_11 : ~halts (TM_from_str "1RB0LC_0RC1RA_1LD0RG_0LE---_0RA0LF_1LE0RA_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_13437_12 : ~halts (TM_from_str "1RB0LC_0RC1RA_1LD0RG_0LE---_0RA0LF_1LE0RA_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_13437_13 : ~halts (TM_from_str "1RB0LC_0RC1RA_1LD0RG_0LE---_0RA0LF_1LE0RA_0RA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E A B [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001110 d1=001010 d1a=- *)
Lemma sbc7_13437_14 : ~halts (TM_from_str "1RB0LC_0RC1RA_1LD0RG_0LE---_0RA0LF_1LE0RA_0RD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D B [1] [0] [0;1;0] [0] [0;0;1;1;1;0] [0;0;1;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.
