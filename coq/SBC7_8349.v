(* SBC7_8349.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8349) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=00000100 d1=01000100 d1a=01 *)
Lemma sbc7_8349_00 : ~halts (TM_from_str "1RB0LE_1RC0RG_1LD0RG_0LD0LA_0LF0RD_1LA0RG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1LC0LG_1RD0LG_0RD0RA_0RF0LD_1RA0LG_0LA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A E (@nil Sym) (@nil Sym) [1;0;0;1] (@nil Sym) [0;0;0;0;0;1;0;0] [0;1;0;0;0;1;0;0] [1;0;0;1;1;0;0;1] [0;1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=10 qR=11 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_8349_01 : ~halts (TM_from_str "1RB0LE_1RC1RG_1LD0RA_0RF0LE_1LA0LC_0RG0LF_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G A [1;0] [1;1] [0;1] [1;1] [0;1;1;1] [0;1;1;0] [0;1;0;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=25000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8349_02 : ~halts (TM_from_str "1RB0LF_0LC0RG_0LA0RD_1RE1RG_1LA1RG_1LD---_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC0LG_0RA0LD_1LE1LG_1RA1LG_1RD---_0RC1RB")). check_mirror_id7_bec. solve_sbc7b_vm 25000%N 3%nat G D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 20000%N. Qed.

(* SBC7B mir=True T0=25000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_8349_03 : ~halts (TM_from_str "1RB0LF_0LC1LD_0LA0RD_1RE0LG_1LA1RB_1LD---_0RB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0RC1RD_0RA0LD_1LE0RG_1RA1LB_1RD---_0LB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 25000%N 3%nat B D A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 20000%N. Qed.

(* SBC7 mir=True T0=25000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_8349_04 : ~halts (TM_from_str "1RB0LF_0RC---_1RD0RA_1LE0RC_0LC0LF_1LG1RE_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC---_1LD0LA_1RE0LC_0RC0RF_1RG1LE_0RA0RG")). check_mirror_id7_bec. solve_sbc7_vm 25000%N 6%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 20000%N. Qed.

(* SBC7B mir=True T0=25000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8349_05 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD0LA_1LE---_1LC1LE_1LA0LG_0RF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_0LC0LA_1LD0RA_1RE---_1RC1RE_1RA0RG_0LF1LE")). check_mirror_id7_bec. solve_sbc7b_vm 25000%N 2%nat C A G [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 20000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=00100100 d1=01100100 d1a=01 *)
Lemma sbc7_8349_06 : ~halts (TM_from_str "1RB0LF_0RC0RA_1RD1RG_0LE0RB_1LA1RE_0LD0LF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [0;0;0;1] (@nil Sym) [0;0;1;0;0;1;0;0] [0;1;1;0;0;1;0;0] [0;0;0;1;0;0;0;1] [0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=00 qR=11 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_8349_07 : ~halts (TM_from_str "1RB0LF_1LB1LC_1LD1LF_1LE0RE_0RA0LC_1RF0LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RB1RC_1RD1RF_1RE0LE_0LA0RC_1LF0RG_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A E D [0;0] [1;1] [1;0] [1;1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=25000 bsz=4 qL=1 qR=1 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_8349_08 : ~halts (TM_from_str "1RB0LF_1LC---_0LG0LD_1RE1LG_1RA0LF_1LC0RD_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_0RG0RD_1LE1RG_1LA0RF_1RC0LD_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 25000%N 4%nat E C G [1] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [0;1;0;1] 20000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_8349_09 : ~halts (TM_from_str "1RB0LF_1LC0RD_---0LD_1RA1LE_1LF0LB_0RA1RG_0RE0RE") c0.
Proof. solve_sbc7b_vm 25000%N 3%nat E E D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 20000%N. Qed.

(* SBC7 mir=True T0=25000 bsz=4 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_8349_10 : ~halts (TM_from_str "1RB0LF_1LC0RE_1LD0LC_0LE0LG_1RA0RD_0RA0RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LE_1RD0RC_0RE0RG_1LA0LD_0LA0LE_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 25000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 20000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=00 qR=11 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_8349_11 : ~halts (TM_from_str "1RB0LF_1LC0RG_0RA1RD_0LA0RE_1LD1RA_0RE1LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0;0] [1;1] [1;0] [1;1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_8349_12 : ~halts (TM_from_str "1RB0LF_1LC0RG_1RD0LB_0LE1RE_1RF1RA_0RC0RE_0LA---") c0.
Proof. solve_sbc7b_vm 25000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 20000%N. Qed.

(* SBC7B mir=False T0=25000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_8349_13 : ~halts (TM_from_str "1RB0LF_1LC1RG_1RD0LB_1RG1RE_1RF1RA_0RC0RE_1LC---") c0.
Proof. solve_sbc7b_vm 25000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 20000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=00 qR=11 d0=010111 d1=111111 d1a=111 *)
Lemma sbc7_8349_14 : ~halts (TM_from_str "1RB0LF_1RC0RD_0LB1RF_1LE1RA_0LA1RB_0RG0RE_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C B [0;0] [1;1] [1;1;1] [1;1] [0;1;0;1;1;1] [1;1;1;1;1;1] [1;1;1;1;1;1] [1;1;1] [1;0;1;1;1] 15000%N. Qed.
