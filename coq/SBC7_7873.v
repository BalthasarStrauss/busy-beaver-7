(* SBC7_7873.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7873) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_7873_00 : ~halts (TM_from_str "1RB1LD_0LC1RG_1RD0RB_1LE0RC_1LA0LF_1LE0RD_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;1;1;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_7873_01 : ~halts (TM_from_str "1RB1LD_0LC1RG_1RD0RB_1LE0RC_1LA0LF_1LE0RF_---1RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;1] [1;0;1;1] [1;1;1;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0010 d1=0011 d1a=- *)
Lemma sbc7_7873_02 : ~halts (TM_from_str "1RB1LD_0LC1RG_1RD0RB_1LE0RC_1LF0LD_0RB1LA_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1;0] [0;0;1;1] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0001 d1=1001 d1a=1 *)
Lemma sbc7_7873_03 : ~halts (TM_from_str "1RB1LD_0LC1RG_1RD0RB_1LE0RC_1LF0LD_1RB1LA_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [1;0;0;1] [1;1;1;1] [1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111000 d1=111010 d1a=11101 *)
Lemma sbc7_7873_04 : ~halts (TM_from_str "1RB1LD_0RC---_0LD0RD_0RE0LG_1RF0LE_1RG1RA_0LA0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;1;0] [0;1;0;0;1;0] [1;1;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_7873_05 : ~halts (TM_from_str "1RB1LD_0RC---_0LD0RF_1LE0LB_1RC1LC_1RG1RC_1LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0RD0LF_1RE0RB_1LC1RC_1LG1LC_1RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_7873_06 : ~halts (TM_from_str "1RB1LD_0RC---_0LD1RD_0RE1RF_1LF1LE_0LA0LG_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0LC---_0RD1LD_0LE1LF_1RF1RE_0RA0RG_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7873_07 : ~halts (TM_from_str "1RB1LD_0RC---_0LD1RE_0LA0RG_0RF1LA_1RA1RG_1RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_7873_08 : ~halts (TM_from_str "1RB1LD_0RC---_0LD1RE_0LA1RE_0RF1LE_1RA1RG_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7873_09 : ~halts (TM_from_str "1RB1LD_0RC---_0LD1RF_1RE1RF_1LF1LF_0RG0LA_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7873_10 : ~halts (TM_from_str "1RB1LD_0RC---_0LD1RG_0RE0RG_1LD1LF_0LA0RB_0RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7873_11 : ~halts (TM_from_str "1RB1LD_0RC---_0LD1RG_0RE0RG_1LF0LB_0LA0RB_0RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7873_12 : ~halts (TM_from_str "1RB1LD_0RC---_0LD1RG_0RE0RG_1LF0LD_0LA0RB_0RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7873_13 : ~halts (TM_from_str "1RB1LD_0RC---_0LD1RG_0RE0RG_1LF1LF_0LA0RB_0RF0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7873_14 : ~halts (TM_from_str "1RB1LD_0RC---_0LD1RG_0RE1RG_1LD1LF_0LA0RB_0RF0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
