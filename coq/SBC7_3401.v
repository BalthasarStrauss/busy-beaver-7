(* SBC7_3401.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3401) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=011011 d1a=- *)
Lemma sbc7_3401_00 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1LC_1LA0LC_1LF1LF_0LD---_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD1RC_1RA0RC_1RF1RF_0RD---_0LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A C E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=100101 d1=101101 d1a=1 *)
Lemma sbc7_3401_01 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1LC_1LA0LC_1LF1LG_0LD---_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0LC0LG_1RD1RC_1RA0RC_1RF1RG_0RD---_0LG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_3401_02 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1LF_0LE1LF_1RB1LD_0RF1RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_3401_03 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1LF_0LE1LF_1RF1LD_0RF1RA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_3401_04 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LA0LE_1LF1LD_1RC1RF_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1010 d1a=01 *)
Lemma sbc7_3401_05 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LA0LF_0RF1LD_1LD0RA_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_3401_06 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LA0LF_1RC1LD_1LD0RA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [0;1;0;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100110 d1=100100 d1a=1 *)
Lemma sbc7_3401_07 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LA0LF_1RF1LD_1LD0RA_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1;1;0] [1;0;0;1;0;0] [0;1;0;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100001 d1=101001 d1a=101 *)
Lemma sbc7_3401_08 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LA0RB_1RE1LF_0LA0LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;1;0;0;1] [0;1;0;1;0;1] [1;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3401_09 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LA0RF_0RF1LD_1LD0RB_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_3401_10 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LD0LE_1LF1LD_1RC1RF_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_3401_11 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LE---_1LB0LF_0RC1LD_0RC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_3401_12 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LE---_1RB1LF_0LE1LB_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_3401_13 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LE---_1RG1LF_0LE1LB_0RC0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_3401_14 : ~halts (TM_from_str "1RB0LE_0RC0RG_1LD1RA_0LE0RA_1RG0LF_0RC1LD_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
