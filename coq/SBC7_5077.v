(* SBC7_5077.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5077) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5077_00 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD0LC_0LE---_0LF1LE_1RA1RG_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5077_01 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD0LE_0LC---_0LF1LE_1RA1LE_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5077_02 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD0LE_0LC---_0LF1LE_1RA1RB_0LF0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5077_03 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD0LE_0LC---_0LF1LE_1RA1RB_1RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5077_04 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD0LE_0LC---_0LF1LE_1RA1RG_1RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5077_05 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD0LE_0LC---_1RA1LF_0LE1LF_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_5077_06 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD0LE_0LC---_1RF1LE_1RB1LC_0RB0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5077_07 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD0LE_1LC---_0LF1LE_1RA1RB_1RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5077_08 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD0LE_1LC---_0LF1LE_1RA1RG_1RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5077_09 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD0RE_0LE---_0RA1RF_1LG1LF_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5077_10 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD0RE_1LE---_0RA1RF_1LG1LF_1RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5077_11 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD0RF_1LE1RD_1RA0LD_0RA1LE_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5077_12 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD0RF_1LE1RD_1RA0LD_0RA1LE_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_5077_13 : ~halts (TM_from_str "1RB0RB_1RC1RG_1RD1LA_1LE---_0LG0LF_0RD1LE_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5077_14 : ~halts (TM_from_str "1RB0RC_0LA---_0LD0RA_1RE1LG_0RF0LC_1LC1RE_0LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LC_0RA---_0RD0LA_1LE1RG_0LF0RC_1RC1LE_0RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
