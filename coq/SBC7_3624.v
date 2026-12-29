(* SBC7_3624.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3624) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_3624_00 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RF_1RF1LA_0RC1LC_1RG0LG_1LA1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_3624_01 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RF_1RF1LA_1RD1LE_0RG1RG_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_3624_02 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RF_1RF1LA_1RD1LE_1RA1RG_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100011 d1=100111 d1a=1001 *)
Lemma sbc7_3624_03 : ~halts (TM_from_str "1RB0LE_1RC---_0LD0RG_0LA0RE_0RF1LC_1LC1RA_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A A G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;1;1] [1;0;0;1;1;1] [0;0;1;0;0;1] [1;0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1111 d1a=- *)
Lemma sbc7_3624_04 : ~halts (TM_from_str "1RB0LE_1RC---_0LD1RD_1RF0LA_1LD1LA_1RG0RF_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3624_05 : ~halts (TM_from_str "1RB0LE_1RC---_0LD1RE_0LA1LD_1LD0RF_1RG0RC_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_3624_06 : ~halts (TM_from_str "1RB0LE_1RC---_0LD1RE_0LA1LD_1RC0RF_1RG0RC_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=101101 d1a=1011 *)
Lemma sbc7_3624_07 : ~halts (TM_from_str "1RB0LE_1RC---_0LD1RF_1RF0LA_1LC0RD_1RE0RG_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=101101 d1a=1011 *)
Lemma sbc7_3624_08 : ~halts (TM_from_str "1RB0LE_1RC---_0LD1RF_1RF0LA_1LC0RD_1RG0RG_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111110 d1=011110 d1a=01 *)
Lemma sbc7_3624_09 : ~halts (TM_from_str "1RB0LE_1RC---_0LD1RG_0LA0RE_0RF1LC_1LC1RA_1RE0LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;1;0] [0;1;1;1;1;0] [0;1;0;0;1;0] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_3624_10 : ~halts (TM_from_str "1RB0LE_1RC---_0LD1RG_1RF1LE_0LF0LD_1LD0RB_1RA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC---_0RD1LG_1LF1RE_0RF0RD_1RD0LB_1LA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_3624_11 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LF_1RE1RG_1LF0LC_0LA0RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_3624_12 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LF_1RE1RG_1LF0LC_0LA0RA_1LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_3624_13 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LF_1RE1RG_1LF1LF_0LA0RA_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_3624_14 : ~halts (TM_from_str "1RB0LE_1RC---_0RD0LF_1RE1RG_1LF1LF_0LA0RA_1LD0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1] [1;1;0] 15000%N. Qed.
