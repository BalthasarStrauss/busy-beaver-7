(* SBC7_19832.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19832) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19832_00 : ~halts (TM_from_str "1RB1LE_1RC1LD_1LD1LE_---0LA_0LF0RG_1RC0LG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1LC1RD_1RD1RE_---0RA_0RF0LG_1LC0RG_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E G [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19832_01 : ~halts (TM_from_str "1RB1LE_1RC1LD_1LD1RE_0LA0LB_1RF1RD_0RC0RG_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19832_02 : ~halts (TM_from_str "1RB1LE_1RC1LE_0RD0LG_1LE1RB_0LB1RF_0RC0LA_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101001 d1=101101 d1a=1 *)
Lemma sbc7_19832_03 : ~halts (TM_from_str "1RB1LE_1RC1LE_1RD0RC_0RE0RG_1LF1RF_0LA0LB_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B C D [0] [1] [1;1;0] [1] [1;0;1;0;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19832_04 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD0RA_0LF0LA_0RE0LC_0RA1RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_19832_05 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD0RA_0RF0LA_0RE0LC_---1RG_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19832_06 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD0RA_0RF0LA_0RE0LC_---1RG_1LD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_19832_07 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD0RA_1LF0LA_0RE0LC_0RF1RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19832_08 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD0RA_1RB0LA_0RE0LC_---1RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_19832_09 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD0RA_1RB0LA_0RE0LC_---1RG_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19832_10 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD0RA_1RB0LA_0RE0LC_1RC1RG_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19832_11 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD0RA_1RB0LA_0RE0LF_1LD1RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_19832_12 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD0RA_1RF0LA_0RE0LC_---1RG_0LB0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B A [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_19832_13 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD0RA_1RF0LA_0RE0LC_---1RG_0LG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_19832_14 : ~halts (TM_from_str "1RB1LE_1RC1LF_1LD0RA_1RF0LA_0RE0LC_---1RG_0RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.
