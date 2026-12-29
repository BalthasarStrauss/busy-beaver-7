(* SBC7_2822.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2822) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_2822_00 : ~halts (TM_from_str "1RB0LD_1RC---_1RD1RG_1LE1LC_1LC0LF_0LE1LG_1RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;0;1] [1;1;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2822_01 : ~halts (TM_from_str "1RB0LD_1RC0LA_0LD1RE_1LB1RD_1RF---_1RG0LG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_2822_02 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LA1RF_0LE1LA_1RA1RF_0RG---_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_2822_03 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LB---_0LE1LD_1RE1RF_1RA0RG_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010010 d1=110010 d1a=1 *)
Lemma sbc7_2822_04 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LB0RF_1LE0RA_0LB1RB_1RG1RF_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RA_1RB0LF_1RE0LA_0RB1LB_1LG1LF_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;0] [1;1;0;0;1;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_2822_05 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LB0RF_1LE0RF_0LB0LE_1RB0RG_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RA_1RB0LF_1RE0LF_0RB0RE_1LB0LG_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1111 d1a=111 *)
Lemma sbc7_2822_06 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LB1RE_1LB1LA_1RF---_1RG0RF_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2822_07 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LB1RE_1LB1RC_1RF---_1RG0LG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2822_08 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LB1RE_1LB1RD_1RF---_1RG0LG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2822_09 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LB1RF_0LE1RC_0RB0LA_1RG---_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_2822_10 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LB1RF_0LE1RC_0RB0LA_1RG---_0RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=101011 d1a=1 *)
Lemma sbc7_2822_11 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LB1RG_1RE0LC_0RF---_1LB0RE_1LB0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2822_12 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LD1RC_0LE1LA_0LF0RF_1RG1LB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RA_1RD1LC_0RE1RA_0RF0LF_1LG1RB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2822_13 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LD1RC_0LE1LA_1LF0RG_1RE---_0RE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RA_1RD1LC_0RE1RA_1RF0LG_1LE---_0LE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2822_14 : ~halts (TM_from_str "1RB0LD_1RC0LA_1LD1RC_0LE1LA_1LF0RG_1RE---_0RE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0RA_1RD1LC_0RE1RA_1RF0LG_1LE---_0LE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C D A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
