(* SBC7_9467.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9467) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=001101 d1a=001 *)
Lemma sbc7_9467_00 : ~halts (TM_from_str "1RB1LE_1LB0RC_0RD1RD_1LA1RF_0LD0LG_0RB0RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=001101 d1a=001 *)
Lemma sbc7_9467_01 : ~halts (TM_from_str "1RB1LE_1LB0RC_0RD1RD_1LA1RF_0LD0LG_0RB0RA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9467_02 : ~halts (TM_from_str "1RB1LE_1LB0RC_0RE0LD_1RC0LG_1LF0RF_0LA1RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RB0LC_0LE0RD_1LC0RG_1RF0LF_0RA1LC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000111 d1=010111 d1a=01 *)
Lemma sbc7_9467_03 : ~halts (TM_from_str "1RB1LE_1LB0RC_0RE0RD_1LA1RB_1LF0LA_0LG---_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RB0LC_0LE0LD_1RA1LB_1RF0RA_0RG---_1RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [0;1;0;1;1;1] [0;1;0;0;1;0] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_9467_04 : ~halts (TM_from_str "1RB1LE_1LB0RC_0RE0RD_1LA1RB_1LF0RD_0LG---_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RB0LC_0LE0LD_1RA1LB_1RF0LD_0RG---_1RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_9467_05 : ~halts (TM_from_str "1RB1LE_1LB0RC_1RD0RC_1LA1RF_1RA0LD_0RE0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_9467_06 : ~halts (TM_from_str "1RB1LE_1LB0RC_1RD1RD_1LA1RF_0LD0LG_0RB0RA_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_9467_07 : ~halts (TM_from_str "1RB1LE_1LB0RC_1RD1RD_1LA1RF_0LD0LG_0RB0RA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_9467_08 : ~halts (TM_from_str "1RB1LE_1LB1RC_---0RD_1LE1RF_0LA0RG_0RE1RB_0RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110001 d1=110101 d1a=1101 *)
Lemma sbc7_9467_09 : ~halts (TM_from_str "1RB1LE_1LB1RC_0LC0RD_0RE1LD_1LF0RB_0LG---_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RB1LC_0RC0LD_0LE1RD_1RF0LB_0RG---_1RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;0;1] [1;1;0;1;0;1] [0;0;1;0;0;1] [1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111000 d1=111010 d1a=11101 *)
Lemma sbc7_9467_10 : ~halts (TM_from_str "1RB1LE_1LB1RC_0LC0RD_0RE1RA_1LF0RB_0LG---_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RB1LC_0RC0LD_0LE1LA_1RF0LB_0RG---_1RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;0;0;0] [1;1;1;0;1;0] [0;1;0;0;1;0] [1;1;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_9467_11 : ~halts (TM_from_str "1RB1LE_1LB1RC_0RD0LB_0RE0RB_1LF0RB_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RB1LC_0LD0RB_0LE0LB_1RF0LB_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_9467_12 : ~halts (TM_from_str "1RB1LE_1LB1RC_0RD0LB_0RE1RA_1LF0RB_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RB1LC_0LD0RB_0LE1LA_1RF0LB_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_9467_13 : ~halts (TM_from_str "1RB1LE_1LB1RC_0RD0RD_0RE1LD_1LF0RB_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RB1LC_0LD0LD_0LE1RD_1RF0LB_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B E F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_9467_14 : ~halts (TM_from_str "1RB1LE_1LB1RC_0RD0RD_0RE1RA_1LF0RB_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RB1LC_0LD0LD_0LE1LA_1RF0LB_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.
