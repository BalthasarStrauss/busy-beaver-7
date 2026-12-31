(* SBC7_20415.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20415) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_20415_00 : ~halts (TM_from_str "1RB1RG_1RC0RA_1LD1LG_1RE0LD_1LF1LA_---0RC_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1LC0LA_1RD1RG_1LE0RD_1RF1RA_---0LC_1RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A G C [0] [1] [1;0;1] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_20415_01 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0LE_1LC0LF_1RA1LD_1LD1RD_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B C [0] [1] [1;1;0] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [1;1;0;1;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20415_02 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0LE_1LC0RB_1LF1LF_1LC0LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B A [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20415_03 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0LE_1LD0LC_0LF1LE_1RF1RB_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_20415_04 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD0LF_1LE0RB_1LC0LF_1LE1LE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B A [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20415_05 : ~halts (TM_from_str "1RB1RG_1RC0RA_1RD1RG_0LE---_0LB0LF_0LA1LF_1RE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=101011 d1=011011 d1a=- *)
Lemma sbc7_20415_06 : ~halts (TM_from_str "1RB1RG_1RC0RB_0LD1RE_1LB1LE_0RA0LF_0LD1LA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C B [0] [1] [1;0;0] [1] [1;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=101011 d1=011011 d1a=- *)
Lemma sbc7_20415_07 : ~halts (TM_from_str "1RB1RG_1RC0RB_0LD1RE_1LG1LE_0RA0LF_0LD1LA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F C B [0] [1] [1;0;0] [1] [1;0;1;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_20415_08 : ~halts (TM_from_str "1RB1RG_1RC0RB_0RD0RG_1LE0LC_1LF---_1RC0LA_0LD1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C B A [0] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_20415_09 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0RA_1RB0LE_0RF1LE_0LA0LC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_20415_10 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0RA_1RB0LE_0RF1LE_0LA0LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_20415_11 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0RA_1RB0LE_0RF1LE_0LD0LC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_20415_12 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0RA_1RB0LE_0RF1LE_0LD0LC_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_20415_13 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0RA_1RB0LE_0RF1LE_0LD0LC_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_20415_14 : ~halts (TM_from_str "1RB1RG_1RC0RB_1LD0RA_1RB0LE_1RB1LF_0RF0LC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C B C [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
