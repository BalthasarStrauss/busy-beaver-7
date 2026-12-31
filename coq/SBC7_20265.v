(* SBC7_20265.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20265) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_20265_00 : ~halts (TM_from_str "1RB1RE_1RC1LD_0LD---_0LF1LA_0RG0LB_1RG1RF_1RA1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A A G [1] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20265_01 : ~halts (TM_from_str "1RB1RE_1RC1LD_0RD1LA_1LE0RE_0LB0LF_0RB0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1RD_0LD1RA_1RE0LE_0RB0RF_0LB0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_20265_02 : ~halts (TM_from_str "1RB1RE_1RC1LD_1LB1RA_1LG0RE_---0LF_0LG0RG_0RC1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C E [1] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_20265_03 : ~halts (TM_from_str "1RB1RE_1RC1LD_1LD0RG_---0RA_0LF0RA_1LG0LF_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1LC1RD_1RD0LG_---0LA_0RF0LA_1RG0RF_1LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20265_04 : ~halts (TM_from_str "1RB1RE_1RC1LE_0RD0LG_1LE1RB_0LB0RF_0RC0LD_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20265_05 : ~halts (TM_from_str "1RB1RE_1RC1LE_1LD0LG_---0RB_0LF0RD_1RB0LB_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20265_06 : ~halts (TM_from_str "1RB1RE_1RC1LE_1LD0RA_---0RB_0LF0RD_1LG0LF_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20265_07 : ~halts (TM_from_str "1RB1RE_1RC1LE_1LD0RA_---0RB_0LF0RD_1LG0LF_1RG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20265_08 : ~halts (TM_from_str "1RB1RE_1RC1LE_1LD0RA_---0RB_0LF0RG_1LG0LF_1RD0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20265_09 : ~halts (TM_from_str "1RB1RE_1RC1LE_1LD0RA_0LG0RB_0LF0RD_1RD0LF_---1LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20265_10 : ~halts (TM_from_str "1RB1RE_1RC1LE_1LD0RA_1RD0RB_0LF0RD_1LD0LG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20265_11 : ~halts (TM_from_str "1RB1RE_1RC1LE_1LD0RA_1RD0RB_0LF0RG_1LD0LC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20265_12 : ~halts (TM_from_str "1RB1RE_1RC1LE_1LD0RA_1RD0RB_0LF0RG_1LD0LF_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20265_13 : ~halts (TM_from_str "1RB1RE_1RC1LE_1LD0RA_1RG0RB_0LF0RD_1LD0LC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20265_14 : ~halts (TM_from_str "1RB1RE_1RC1LE_1LD0RA_1RG0RB_0LF0RD_1LD0LF_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
