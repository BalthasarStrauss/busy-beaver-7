(* SBC7_14475.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14475) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_14475_00 : ~halts (TM_from_str "1RB0RA_0RC1LA_1LD1RF_0LE1RD_1RD0LF_1RA0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_14475_01 : ~halts (TM_from_str "1RB0RA_0RC1LA_1LD1RF_0LE1RE_0LF0RD_1RA0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_14475_02 : ~halts (TM_from_str "1RB0RA_0RC1LA_1LD1RF_0LE1RE_0LF0RD_1RG1LD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_14475_03 : ~halts (TM_from_str "1RB0RA_0RC1LA_1RD0LD_0LE0RA_0LB0LF_1LG---_1LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_0LC1RA_1LD0RD_0RE0LA_0RB0RF_1RG---_1RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C E G [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_14475_04 : ~halts (TM_from_str "1RB0RA_0RC1LA_1RD1RE_0LE0RF_1RG1LF_0LD0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C B [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_14475_05 : ~halts (TM_from_str "1RB0RA_0RC1LA_1RD1RE_0LE0RF_1RG1LF_0LD0LB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B G [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_14475_06 : ~halts (TM_from_str "1RB0RA_0RC1LA_1RD1RE_0LE0RF_1RG1LF_0LD1RD_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C B [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [1;0;0;1;0;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14475_07 : ~halts (TM_from_str "1RB0RA_0RC1LB_0LC1RD_1RE1RF_0LB---_1RA0LG_1LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A A F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14475_08 : ~halts (TM_from_str "1RB0RA_0RC1LB_0LD1RD_1RE1RF_0LB---_1RA0LG_1LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A A F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14475_09 : ~halts (TM_from_str "1RB0RA_0RC1LB_0LD1RE_1LB---_---1RF_1RA0LG_1LA1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A A F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14475_10 : ~halts (TM_from_str "1RB0RA_0RC1LB_0LD1RE_1LB0LG_---1RF_1RA0LG_1LA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A A F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14475_11 : ~halts (TM_from_str "1RB0RA_0RC1LB_0LD1RE_1LB0RA_---1RF_1RA0LG_1LD1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14475_12 : ~halts (TM_from_str "1RB0RA_0RC1LB_0LD1RE_1LB1LA_---1RF_1RA0LG_1RC1LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A A F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14475_13 : ~halts (TM_from_str "1RB0RA_0RC1LB_0LD1RE_1LB1LF_---1RF_1RA0LG_1LA1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A A F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14475_14 : ~halts (TM_from_str "1RB0RA_0RC1LB_0LD1RE_1LB1LG_1LD1RF_1RA0LD_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.
