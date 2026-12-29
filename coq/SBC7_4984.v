(* SBC7_4984.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4984) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4984_00 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD0LB_0LE---_1RG0LF_1LE1LE_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4984_01 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD0LD_0LE---_1LG0LF_1LE1LE_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4984_02 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD0LD_1LE0RG_1LF0LD_1RB1LF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4984_03 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD0LD_1LE0RG_1LF0LD_1RB1LF_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4984_04 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD0LD_1LE0RG_1RF0LD_1RB1LF_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4984_05 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD0LD_1LE0RG_1RF0LD_1RB1LF_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4984_06 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD0LD_1RE1LF_0LD---_1LG0LD_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4984_07 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD0LD_1RE1LF_0LD---_1RG0LD_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=00 d1a=1 *)
Lemma sbc7_4984_08 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD0LE_0LC---_1LF0RA_1LE1LG_1RB0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [0;0] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=00 d1a=01 *)
Lemma sbc7_4984_09 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD0LE_0LC---_1LF0RA_1LE1LG_1RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [0;0] [1;1] [0;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4984_10 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD0LE_0LC---_1LF0RC_1LG1LE_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4984_11 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD0LE_0LC---_1LF0RC_1RG1LE_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4984_12 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD0LE_0LC---_1LF1LF_1LG0LE_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_4984_13 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD0LE_0LC---_1LF1LF_1RG0LE_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=00 d1a=01 *)
Lemma sbc7_4984_14 : ~halts (TM_from_str "1RB0RB_0RC1RA_1RD0LE_1LC---_1LF0RA_1LE1LG_1RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [0;0] [1;1] [0;1] [0] 15000%N. Qed.
