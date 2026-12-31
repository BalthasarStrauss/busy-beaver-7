(* SBC7_11437.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11437) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11437_00 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LA0RG_---0LE_0LG1LF_1LG0RC_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LF_1RA0LG_---0RE_0RG1RF_1RG0LC_1RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11437_01 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LA0RG_0LG0LE_---1LF_1LC0RC_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LF_1RA0LG_0RG0RE_---1RF_1RC0LC_1RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11437_02 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LA1LB_---0LE_0LG1LF_1LG0RC_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LF_1RA1RB_---0RE_0RG1RF_1RG0LC_1RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_11437_03 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LA1RE_0LG1LE_0RB0LD_0LE---_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_11437_04 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LA1RG_---0LE_1LF1RE_0LG0LE_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11437_05 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD---_1RG0LE_1LD0LF_0RG1RG_1LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11437_06 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD0RA_0LG0RE_---0LF_0RC0LF_1LB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11437_07 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD0RA_0LG1RE_---1LB_0RC0LF_1LB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_11437_08 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD0RA_0RG0LE_---1LF_0LA1LA_0LB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_11437_09 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD0RA_0RG0LE_---1LF_0LA1LA_0LG0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11437_10 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD0RA_1RC0LE_0LF0LC_0RC0RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11437_11 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD0RA_1RC0LE_0LF0LC_0RC0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11437_12 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD0RA_1RC0LE_0LF0LC_0RC1RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11437_13 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD0RA_1RC0LE_0LF0LE_0RC0RG_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11437_14 : ~halts (TM_from_str "1RB1RD_1RC0RF_1LD0RA_1RC0LE_0LF0LE_0RC0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.
