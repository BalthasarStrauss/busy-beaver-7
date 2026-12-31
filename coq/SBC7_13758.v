(* SBC7_13758.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13758) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011101 d1=001101 d1a=- *)
Lemma sbc7_13758_00 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD0RF_1LC0LE_1LA0LG_0RG0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [1] [1;0;0] [1] [0;1;1;1;0;1] [0;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13758_01 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD1LE_1LB1RF_---0LF_0RG1LB_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_13758_02 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD1RF_1LC0LE_1LA0LF_0RA1LG_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A A F [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=101110 d1=100110 d1a=1 *)
Lemma sbc7_13758_03 : ~halts (TM_from_str "1RB0LD_1RC0RA_0RD1RG_1LE0LF_0RD0RC_1LA0LG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A A G [1] [0] [0;0;1] [0] [1;0;1;1;1;0] [1;0;0;1;1;0] [0;0;1;0;0;1] [1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=100101 d1=101101 d1a=01 *)
Lemma sbc7_13758_04 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RE_0LE0LC_1RF0LG_0RB1RC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C B [0] [1] [1;0;0] [1] [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_13758_05 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_0LE1RD_0RA0LC_1RG1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [0] [1;0;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_13758_06 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA0RF_0LE1RD_1LG0LC_1RG1RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [0] [1;0;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_13758_07 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LA1RE_0LE1RD_1LF0LC_0RB0RG_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [0] [0] [1;0;0] [0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_13758_08 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD1LG_1LG0RE_---0RF_0LC1LA_0RE0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD1RG_1RG0LE_---0LF_0RC1RA_0LE0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C C G [1] [0] [1;0] [0] [0;1;1;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13758_09 : ~halts (TM_from_str "1RB0LD_1RC0RA_1LD1RF_1LA1LE_0RB0LA_0RG1RF_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LA_1RD1LF_1RA1RE_0LB0RA_0LG1LF_1RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat F E D [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_13758_10 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD0LG_1LE1LC_1LC0LF_---1LB_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [1] [0;0;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_13758_11 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD0LG_1LE1LC_1LC0LF_---1LB_1RB1RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B A [1] [1] [0;0;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_13758_12 : ~halts (TM_from_str "1RB0LD_1RC0RA_1RD1RB_1LE0RA_1LG0LF_---1LB_1RE1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B B C [1] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13758_13 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RA_1LE0RG_0LF0RB_1LA1RC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_13758_14 : ~halts (TM_from_str "1RB0LD_1RC0RB_0RD0RF_1LE0LC_1LA0RA_---1RG_0RB1LE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B F [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
