(* SBC7_14560.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14560) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_14560_00 : ~halts (TM_from_str "1RB0RB_0RC1RA_1LD1RE_0LE1LB_1RF0LF_0LB0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F F B [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_14560_01 : ~halts (TM_from_str "1RB0RB_0RC1RA_1LD1RE_0LE1LB_1RG0LF_1RC1LD_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G B [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_14560_02 : ~halts (TM_from_str "1RB0RB_0RC1RA_1LD1RE_0LE1LB_1RG0LF_1RC1LD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F G B [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14560_03 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD0LB_0LE---_1LG0LF_1LE1LE_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14560_04 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD0LD_0LE---_1LG0LF_1LE1LE_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14560_05 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD0LE_0LC---_1LF1LF_1LG0LE_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14560_06 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD0LF_0LE---_1LG0LF_1LE1LE_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011111 d1=011011 d1a=- *)
Lemma sbc7_14560_07 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD0RF_1LE1LE_0LF1LB_1LG0LD_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E F A [1] [0] [0;0;1] [0] [0;1;1;1;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=1 *)
Lemma sbc7_14560_08 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD0RG_1RE1LF_0LD---_0LG1LB_1LA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14560_09 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD1LE_0LC---_1RF1LF_1LG0LE_1RB0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14560_10 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD1RD_0LE---_1LG0LF_1LE1LE_1RB0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G A B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_14560_11 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD1RF_1RE1LG_1LC---_1RA0LD_0LF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=101101 d1a=- *)
Lemma sbc7_14560_12 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD1RG_1RE1LF_0LD---_0LG1LB_1RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D A B [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14560_13 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_0LE0LF_1LA1RE_1LD1LG_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_0RE0RF_1RA1LE_1RD1RG_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14560_14 : ~halts (TM_from_str "1RB0RB_0RC1RB_1LC1LD_1LA0LE_0RF1LF_0LG0RD_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_0LC1LB_1RC1RD_1RA0RE_0LF1RF_0RG0LD_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
