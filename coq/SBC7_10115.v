(* SBC7_10115.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10115) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10115_00 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RB_1LA0LC_0LD0RC_0LG1LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_10115_01 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RB_1LA0LC_0LD0RC_1RB0LG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_10115_02 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RB_1LA0LC_0LD0RC_1RB1LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_10115_03 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RB_1LA0LC_1LD0RC_0LG1LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10115_04 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RB_1LA0LC_1LD0RC_0LG1LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_10115_05 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RB_1LA0LC_1LD0RC_1RB0LG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_10115_06 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RB_1LA0LC_1LD0RC_1RB0LG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_10115_07 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RB_1LA0LC_1LD0RC_1RB1LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_10115_08 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RB_1LA0LE_1LD0RC_0LG1LD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10115_09 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RB_1LA0LE_1LD0RC_0LG1LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_10115_10 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RB_1LA0LE_1LD0RC_1RB0LG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_10115_11 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RB_1LA0LE_1LD0RC_1RB0LG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_10115_12 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RB_1LA0LE_1LD0RC_1RB1LG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=101 d1a=1 *)
Lemma sbc7_10115_13 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RB_1LA0LE_1LD0RC_1RB1LG_1RD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;0;1] [1;1;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10115_14 : ~halts (TM_from_str "1RB1LF_1RC1RE_1LD0RB_1RA0LE_1LD0RC_0LG1LF_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
