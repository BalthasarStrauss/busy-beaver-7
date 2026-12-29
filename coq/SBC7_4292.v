(* SBC7_4292.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4292) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4292_00 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LA0RD_0RB1RC_0RF---_1RG0LE_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_4292_01 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LA0RD_0RB1RC_0RF---_1RG0LG_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G F B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4292_02 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LA0RD_0RB1RC_0RF---_1RG1RC_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4292_03 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LA0RD_0RB1RC_0RF---_1RG1RG_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_4292_04 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LA0RD_0RB1RD_0RF---_1RG1RC_0LD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101000 d1=101010 d1a=- *)
Lemma sbc7_4292_05 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LA1LD_0LC1RE_0RF---_0RA1RF_0LD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LE_1RA1RD_0RC1LE_0LF---_0LA1LF_0RD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101000 d1=101010 d1a=- *)
Lemma sbc7_4292_06 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LA1LD_0LC1RE_0RF---_0RA1RF_0LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LE_1RA1RD_0RC1LE_0LF---_0LA1LF_0RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B A C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [1;0;0;1;0;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_4292_07 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LA1LD_1LA---_1RG0RF_1RG1LB_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LE_1RA1RD_1RA---_1LG0LF_1LG1RB_1RC0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_4292_08 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LA1LD_1LC---_1RG0LF_0RB0RA_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LE_1RA1RD_1RC---_1LG0RF_0LB0LA_0RF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_4292_09 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LA1LD_1LC---_1RG0LF_1LA0RA_0LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LE_1RA1RD_1RC---_1LG0RF_1RA0LA_0RF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_4292_10 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LA1RD_1LE---_0RF0LB_1RB0RF_1LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_0RC0LE_1RA1LD_1RE---_0LF0RB_1LB0LF_1RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4292_11 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LA1RD_1LE0LF_1RC0RF_---0RB_0RB0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4292_12 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LA1RD_1LE0LF_1RC0RF_---0RB_1LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4292_13 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LB1RD_0RB0RA_1RC1RF_1LA---_1LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_4292_14 : ~halts (TM_from_str "1RB0LG_0LC0RE_1LB1RD_0RB1RA_1RC1RF_1LA---_1LA0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
