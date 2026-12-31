(* SBC7_9468.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9468) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9468_00 : ~halts (TM_from_str "1RB1LE_1LB1RC_0RE0LD_0RC1LC_1LF1RD_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RB1LC_0LE0RD_0LC1RC_1RF1LD_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9468_01 : ~halts (TM_from_str "1RB1LE_1LB1RC_0RF0RD_1RE0RC_0LA0LE_1RA1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_9468_02 : ~halts (TM_from_str "1RB1LE_1LB1RC_1LB0RD_0RE0RB_1LF0RB_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RB1LC_1RB0LD_0LE0LB_1RF0LB_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_9468_03 : ~halts (TM_from_str "1RB1LE_1LB1RC_1LB0RD_0RE1LD_1LF0RB_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RB1LC_1RB0LD_0LE1RD_1RF0LB_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_9468_04 : ~halts (TM_from_str "1RB1LE_1LB1RC_1LB0RD_0RE1RA_1LF0RB_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RB1LC_1RB0LD_0LE1LA_1RF0LB_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9468_05 : ~halts (TM_from_str "1RB1LE_1LB1RC_1RA0LD_---1LC_1RF1LE_1RC1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_9468_06 : ~halts (TM_from_str "1RB1LE_1LB1RC_1RD1RC_0LA1RF_0LA1LF_1RG0RA_---1LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_9468_07 : ~halts (TM_from_str "1RB1LE_1LB1RC_1RD1RC_0LA1RF_0LA1LF_1RG0RA_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F C (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100010 d1=101010 d1a=101 *)
Lemma sbc7_9468_08 : ~halts (TM_from_str "1RB1LE_1LC---_0LA1RD_0RE0LC_0LF0RC_0RB1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC---_0RA1LD_0LE0RC_0RF0LC_0LB1RG_0RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;0;0;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_9468_09 : ~halts (TM_from_str "1RB1LE_1LC---_0LA1RD_1RF0RB_0LD0LA_1RC0RG_0RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_9468_10 : ~halts (TM_from_str "1RB1LE_1LC---_0LA1RD_1RF0RB_0LD0LA_1RC0RG_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9468_11 : ~halts (TM_from_str "1RB1LE_1LC---_0LE0RD_0RF0LB_1RD1LC_1RA1RG_0RC0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9468_12 : ~halts (TM_from_str "1RB1LE_1LC---_0LE0RD_0RF0LB_1RD1LC_1RA1RG_0RC1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9468_13 : ~halts (TM_from_str "1RB1LE_1LC---_0LE0RD_0RF0LB_1RD1LC_1RA1RG_0RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9468_14 : ~halts (TM_from_str "1RB1LE_1LC---_0LE0RD_0RF0LB_1RD1LC_1RA1RG_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
