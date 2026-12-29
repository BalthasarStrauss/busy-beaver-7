(* SBC7_6666.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 6666) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_6666_00 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RF0LD_0RE1LF_1RC---_1LB0RA_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6666_01 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RF0LD_1LA1LE_1RF0LB_1RA1RE_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_6666_02 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RF0LD_1RE1LF_0LF---_1LB0RA_1RD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D C G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;1;1;0;1;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101000 d1=101010 d1a=10101 *)
Lemma sbc7_6666_03 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RF1RB_1LA1LE_0LB---_0RA0RC_0RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [0;1;0;0;1;0] [1;0;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_6666_04 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RF1RB_1LA1LE_0LB---_0RA0RC_0RC1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101000 d1=101010 d1a=10101 *)
Lemma sbc7_6666_05 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RF1RB_1LA1LE_0LB---_0RA0RC_0RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;0;0;0] [1;0;1;0;1;0] [0;1;0;0;1;0] [1;0;1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000101 d1=010101 d1a=01 *)
Lemma sbc7_6666_06 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RF1RB_1LA1LE_0LB---_0RA0RC_0RC1RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;0;1] [0;1;0;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_6666_07 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RF1RB_1LA1LE_0LB0LB_0RA1RC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_6666_08 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RF1RB_1LA1LE_0LB0RC_0RA1RC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_6666_09 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RF1RB_1LA1LE_0LB0RD_0RA1RC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100011 d1=111011 d1a=111 *)
Lemma sbc7_6666_10 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RF1RB_1LA1LE_1RC0LB_0RA1RC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;0;1;1] [1;1;1;0;1;1] [1;0;0;1;0;0] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000111 d1=110111 d1a=11 *)
Lemma sbc7_6666_11 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RF1RB_1LA1LE_1RD0LB_0RA1RC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;1;1;1] [1;1;0;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6666_12 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RF1RB_1LA1LE_1RF0LB_1RA1RC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6666_13 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RF1RB_1LA1LE_1RF0LB_1RA1RC_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_6666_14 : ~halts (TM_from_str "1RB0RG_1LC0LD_1RF1RB_1LA1LE_1RF0LB_1RA1RE_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E A F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.
