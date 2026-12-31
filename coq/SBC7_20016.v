(* SBC7_20016.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20016) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=- *)
Lemma sbc7_20016_00 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1LA1LG_1RF1LG_1RB0RA_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_20016_01 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1LE0LF_1RA0LG_0LF1RB_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_20016_02 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1LE0LF_1RA0LG_0LF1RG_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_20016_03 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1LE0LG_1LF0LG_0RA1RF_1LC0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E E A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_20016_04 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1LE1LF_1RA0LG_0RE0LD_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_20016_05 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1LE1LF_1RA0LG_1RC0LD_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_20016_06 : ~halts (TM_from_str "1RB1RA_1LC0RE_---0LD_1LE1LF_1RA0LG_1RF0LD_1LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_20016_07 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LG1LD_1LA0RG_1RF1RF_0RB1LA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=111 *)
Lemma sbc7_20016_08 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LG1LD_1LE0RG_1RF1RF_0RB1LA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=111 *)
Lemma sbc7_20016_09 : ~halts (TM_from_str "1RB1RA_1LC0RE_0LG1LD_1LE0RG_1RF1RF_0RB1RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A E [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_20016_10 : ~halts (TM_from_str "1RB1RA_1LC0RE_0RE0LD_1LE1LC_1RA0LF_1LG0RA_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A B [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_20016_11 : ~halts (TM_from_str "1RB1RA_1LC0RE_1LF0LD_1LE0LG_1LF0LB_0RA---_1LC1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_20016_12 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RA0LD_1LB1RB_0RC0RF_1RB0RG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_20016_13 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RA0LD_1LB1RB_0RC0RF_1RB1RG_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20016_14 : ~halts (TM_from_str "1RB1RA_1LC0RE_1RB0LD_1LB1LF_1LE1RA_1LC0LG_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC0LE_1LB0RD_1RB1RF_1RE1LA_1RC0RG_---0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;0;1;0] 15000%N. Qed.
