(* SBC7_10422.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10422) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_10422_00 : ~halts (TM_from_str "1RB1LG_1RC0LD_1RD---_1LE1RA_1RD0LF_1LD0LE_1RD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RD_1LD---_1RE1LA_1LD0RF_1RD0RE_1LD0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_10422_01 : ~halts (TM_from_str "1RB1LG_1RC0LD_1RD0RB_1LE0RA_0LA0LF_---0LA_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011011 d1=011111 d1a=- *)
Lemma sbc7_10422_02 : ~halts (TM_from_str "1RB1LG_1RC0LD_1RD0RB_1LE0RA_0LA0LF_---0LA_0RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D A B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [0;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011011 d1=111011 d1a=1 *)
Lemma sbc7_10422_03 : ~halts (TM_from_str "1RB1LG_1RC0LD_1RD0RB_1LE0RA_0RG0LF_---0LA_0RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [1;1;1;0;1;1] [0;0;1;0;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_10422_04 : ~halts (TM_from_str "1RB1LG_1RC0LD_1RD0RB_1LE0RA_1RA0LF_---0LA_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101101 d1=111101 d1a=11 *)
Lemma sbc7_10422_05 : ~halts (TM_from_str "1RB1LG_1RC0LD_1RD0RE_0LE0RA_0LG0RF_1LE---_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;0;1] [0;1;0;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10422_06 : ~halts (TM_from_str "1RB1LG_1RC0LD_1RD0RE_1LB0LD_1RF---_0RA0RG_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 6%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=111 *)
Lemma sbc7_10422_07 : ~halts (TM_from_str "1RB1LG_1RC0LE_0LC1RD_1RE---_1LF0RB_1RF1RA_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1;1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_10422_08 : ~halts (TM_from_str "1RB1LG_1RC0LE_0LD---_1LF0LE_0LE1LD_1RA1RF_0RF1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_10422_09 : ~halts (TM_from_str "1RB1LG_1RC0LE_0LD---_1LF0LE_1RC1LD_1RA1RF_0RF1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_10422_10 : ~halts (TM_from_str "1RB1LG_1RC0LE_0LD0RA_0RB0RE_1LF1RD_0LA---_0RG0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10422_11 : ~halts (TM_from_str "1RB1LG_1RC0LE_0LD0RF_1LB0RE_0RC0LC_1RD1RG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B C D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_10422_12 : ~halts (TM_from_str "1RB1LG_1RC0LE_0LD1LD_0LA0RE_0RF1LC_1LB1RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1LC0RE_0RD1RD_0RA0LE_0LF1RC_1RB1LB_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_10422_13 : ~halts (TM_from_str "1RB1LG_1RC0LE_0RD---_0RE0LA_1LF1RB_0LG1RF_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001011 d1a=- *)
Lemma sbc7_10422_14 : ~halts (TM_from_str "1RB1LG_1RC0LE_0RD---_0RE0LA_1LF1RB_0LG1RG_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1] 15000%N. Qed.
