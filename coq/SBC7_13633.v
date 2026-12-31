(* SBC7_13633.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13633) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13633_00 : ~halts (TM_from_str "1RB0LD_0LC1RG_---0RD_1LE0RG_0LF0RB_1LA0RA_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13633_01 : ~halts (TM_from_str "1RB0LD_0LC1RG_---0RD_1LE0RG_0LF0RB_1RE1LA_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13633_02 : ~halts (TM_from_str "1RB0LD_0LC1RG_---0RD_1LE0RG_0LF0RB_1RE1LA_0RA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_13633_03 : ~halts (TM_from_str "1RB0LD_0LC1RG_0LE0RD_1LC1RG_1LF---_0LG1LG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_13633_04 : ~halts (TM_from_str "1RB0LD_0LC1RG_0LE0RD_1LC1RG_1LF---_1RF1LG_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13633_05 : ~halts (TM_from_str "1RB0LD_0LC1RG_0LF0RD_1RE1LB_1LC0RA_1LD0LC_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1LG_0RF0LD_1LE1RB_1RC0LA_1RD0RC_---1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13633_06 : ~halts (TM_from_str "1RB0LD_0LC1RG_0LF0RD_1RE1LB_1LC0RA_1LD0LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC1LG_0RF0LD_1LE1RB_1RC0LA_1RD0RC_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_13633_07 : ~halts (TM_from_str "1RB0LD_0LC1RG_0RA0RD_1LE0RC_0LF0RB_1LB---_0RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_13633_08 : ~halts (TM_from_str "1RB0LD_0LC1RG_0RA0RD_1LE0RG_0LF0RB_1LB---_0RA1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13633_09 : ~halts (TM_from_str "1RB0LD_0LC1RG_0RD0RB_1LE0RG_0LF0RB_1LA---_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_13633_10 : ~halts (TM_from_str "1RB0LD_0LC1RG_0RD1RC_1LE0RA_0LF0RC_1LC1LF_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13633_11 : ~halts (TM_from_str "1RB0LD_0LC1RG_0RE0RD_1LB---_1RF0LF_1LA0RG_0RE0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E G [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13633_12 : ~halts (TM_from_str "1RB0LD_0LC1RG_0RE1RD_0RB1RF_1LF---_0LA0RD_0RF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13633_13 : ~halts (TM_from_str "1RB0LD_0LC1RG_0RG0RD_1LE0RB_0LF0RB_1LA---_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_13633_14 : ~halts (TM_from_str "1RB0LD_0LC1RG_1LA0RD_1LE0RG_0LF0RB_0RB---_0RA0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.
