(* SBC7_10068.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10068) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10068_00 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LD0LD_0LA0RE_1RB1LD_0LB1LG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RD_1RD0RD_0RA0LE_1LB1RD_0RB1RG_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10068_01 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LD0LD_0LA0RE_1RB1LD_0LB1LG_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RD_1RD0RD_0RA0LE_1LB1RD_0RB1RG_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10068_02 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LD0LD_0LA0RE_1RB1LD_0LB1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RD_1RD0RD_0RA0LE_1LB1RD_0RB1RG_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10068_03 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LD0LD_0LA0RE_1RB1LD_0LB1LG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RD_1RD0RD_0RA0LE_1LB1RD_0RB1RG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10068_04 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LD0RD_0LG1RE_0LA0LB_0RC---_1RF1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RD_1RD0LD_0RG1LE_0RA0RB_0LC---_1LF1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_10068_05 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LD0RE_1LB0LD_1RF---_1RA0RG_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001 d1=011 d1a=01 *)
Lemma sbc7_10068_06 : ~halts (TM_from_str "1RB1LF_1RC0LD_1LD0RE_1LB0LD_1RF---_1RA0RG_1LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [0;1;1] [0;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_10068_07 : ~halts (TM_from_str "1RB1LF_1RC0LD_1RD0LE_1LC1RA_1LD0LC_1RD0RG_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RD_1LD0RE_1RC1LA_1RD0RC_1LD0LG_---0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_10068_08 : ~halts (TM_from_str "1RB1LF_1RC0LD_1RD0RB_1LE0RA_0LA0LF_1RG0LA_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110110 d1=111110 d1a=- *)
Lemma sbc7_10068_09 : ~halts (TM_from_str "1RB1LF_1RC0LD_1RD0RB_1LE0RA_0LG0LF_0RB0LA_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;0] [1;1;1;1;1;0] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_10068_10 : ~halts (TM_from_str "1RB1LF_1RC0LD_1RD0RB_1LE0RA_0LG0LF_0RB0LA_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_10068_11 : ~halts (TM_from_str "1RB1LF_1RC0LD_1RD0RB_1LE0RA_1LG0LF_0RB0LA_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110110 d1=110111 d1a=11 *)
Lemma sbc7_10068_12 : ~halts (TM_from_str "1RB1LF_1RC0LD_1RD0RB_1LE0RA_1RA0LF_1RG0LA_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;0] [1;1;0;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101101 d1=101111 d1a=1 *)
Lemma sbc7_10068_13 : ~halts (TM_from_str "1RB1LF_1RC0LD_1RD0RG_1LE0RA_0LA0LF_0RB0LA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;0;1;1;1;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110110 d1=110111 d1a=11 *)
Lemma sbc7_10068_14 : ~halts (TM_from_str "1RB1LF_1RC0LD_1RD0RG_1LE0RA_0LA0LF_0RB0LA_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;0] [1;1;0;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;0] 15000%N. Qed.
