(* SBC7_6641.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6641) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_6641_00 : ~halts (TM_from_str "1RB0RG_0RC1RE_1RD0LB_1LE0RE_1RA0LF_0LE0LD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_6641_01 : ~halts (TM_from_str "1RB0RG_0RC1RE_1RD0LF_1LE0RE_1RA0LF_0LE0LD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111 d1=011 d1a=- *)
Lemma sbc7_6641_02 : ~halts (TM_from_str "1RB0RG_0RC1RE_1RD1RD_1LE0RE_1RA0LF_0LE0LD_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1] [0;1;1] [0;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_6641_03 : ~halts (TM_from_str "1RB0RG_0RC1RF_0LD---_0LE1LD_1RA1RF_0LD1RG_0RE0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_6641_04 : ~halts (TM_from_str "1RB0RG_0RC1RF_0LD1RA_1LE0RC_1RC1LF_1RD0LF_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F A D (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;1;1;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=110000 d1=110010 d1a=11001 *)
Lemma sbc7_6641_05 : ~halts (TM_from_str "1RB0RG_0RC1RF_0RD0RB_1LE1RA_0LF1RF_0LA0LB_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;0;0;0] [1;1;0;0;1;0] [0;1;0;0;1;0] [1;1;0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_6641_06 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD---_1RD0LE_0LG0LF_1RG1LD_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_6641_07 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD---_1RD0LE_1LB0LF_1RG1LD_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_6641_08 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD---_1RD0LE_1LB0LF_1RG1LD_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_6641_09 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD---_1RD0LE_1LD0LF_1RG1LD_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110111 d1=111111 d1a=111 *)
Lemma sbc7_6641_10 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD---_1RD0LE_1LD0LF_1RG1LD_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6641_11 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD0LE_1RC---_1LB0LF_1RG1LC_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_6641_12 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD0LE_1RC---_1LC0LF_1RG1LC_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_6641_13 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD0RB_1LE1LE_1RC0LB_1RA1RG_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_6641_14 : ~halts (TM_from_str "1RB0RG_0RC1RF_1LD0RG_0LE0RG_1LA0RF_0RB---_0RD0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;1;1] 15000%N. Qed.
