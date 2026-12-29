(* SBC7_1163.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1163) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_1163_00 : ~halts (TM_from_str "1RB0LA_1RC---_0RD0LG_1RE0RA_0LF0LF_1RA1LG_0LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_1163_01 : ~halts (TM_from_str "1RB0LA_1RC---_0RD0LG_1RE0RA_0LF0RG_1RA1LG_0LE0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_1163_02 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0RE_1LE1LD_1LF0LG_0RA1LC_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_1RD0LE_1RE1RD_1RF0RG_0LA1RC_0LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1163_03 : ~halts (TM_from_str "1RB0LA_1RC---_1LD0RG_0LG0RE_1RA1RF_0RC0LF_0RE0LF") c0.
Proof. solve_sbc7_vm 5000%N 7%nat G F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_1163_04 : ~halts (TM_from_str "1RB0LA_1RC---_1RD0LF_0LE0RD_0RG0RF_1LD1LG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_1163_05 : ~halts (TM_from_str "1RB0LA_1RC---_1RD0LG_0LE0RD_0RG0RF_1LD0LF_0RA1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_1163_06 : ~halts (TM_from_str "1RB0LA_1RC---_1RD0LG_1LE0RD_0RF1LE_---0RA_1LD1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_1163_07 : ~halts (TM_from_str "1RB0LA_1RC---_1RD0LG_1LE0RD_0RF1LE_0RA0LE_1LD1LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_1163_08 : ~halts (TM_from_str "1RB0LA_1RC---_1RD0RE_1LE1LD_1RG0LF_1LD0RE_1RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_1LD0LE_1RE1RD_1LG0RF_1RD0LE_1LA0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_1163_09 : ~halts (TM_from_str "1RB0LA_1RC---_1RD0RG_0LE0RD_0RF1LF_0RA0LG_1LD0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_1163_10 : ~halts (TM_from_str "1RB0LA_1RC---_1RD0RG_0LE0RD_0RF1LF_0RA0LG_1LD1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_1163_11 : ~halts (TM_from_str "1RB0LA_1RC0LC_0LD0RE_1LB1RD_1RF---_0LA0RG_0RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C B F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1163_12 : ~halts (TM_from_str "1RB0LA_1RC0LC_0RD0LC_1LE1RF_0LB0RG_0RE1LA_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_1163_13 : ~halts (TM_from_str "1RB0LA_1RC0LC_0RD0LE_1LE1RD_0LB1RF_0RG0RA_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_1163_14 : ~halts (TM_from_str "1RB0LA_1RC0LC_0RD0LE_1LE1RF_0LB1RG_0RA1RE_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
