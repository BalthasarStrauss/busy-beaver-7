(* SBC7_833.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 833) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_833_00 : ~halts (TM_from_str "1RB---_1LC1RC_1RE0LD_1RA1LG_0RF1RE_0RD0RC_1LF1LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_833_01 : ~halts (TM_from_str "1RB---_1LC1RC_1RE0RD_1LE0RD_0LF0RE_0RA1LG_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_833_02 : ~halts (TM_from_str "1RB---_1LC1RC_1RE0RD_1RG0RB_0LC0LF_0LG1LF_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_833_03 : ~halts (TM_from_str "1RB---_1LC1RC_1RE0RD_1RG0RB_0LD0LF_0LG1LF_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_833_04 : ~halts (TM_from_str "1RB---_1LC1RC_1RE0RD_1RG0RB_0LE0LF_0LG1LF_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_833_05 : ~halts (TM_from_str "1RB---_1LC1RC_1RE0RD_1RG0RB_0LF0LF_0LG1LF_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_833_06 : ~halts (TM_from_str "1RB---_1LC1RC_1RE0RD_1RG0RB_0RB0LF_0LG1LF_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_833_07 : ~halts (TM_from_str "1RB---_1LC1RC_1RE0RD_1RG0RB_1LE0LF_0LG1LF_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_833_08 : ~halts (TM_from_str "1RB---_1LC1RC_1RE0RD_1RG0RB_1LF0LF_0LG1LF_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_833_09 : ~halts (TM_from_str "1RB---_1LC1RC_1RE0RD_1RG0RB_1RB0LF_0LG1LF_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_833_10 : ~halts (TM_from_str "1RB---_1LC1RC_1RE1RD_0LF0RE_1LF0RC_1LG0LE_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G D C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_833_11 : ~halts (TM_from_str "1RB---_1LC1RC_1RE1RD_1LF0RE_1LF0RC_1LG0LE_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_833_12 : ~halts (TM_from_str "1RB---_1LC1RC_1RE1RD_1LF0RE_1LF0RC_1RG0LD_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_833_13 : ~halts (TM_from_str "1RB---_1LC1RC_1RE1RD_1LF0RE_1LF0RC_1RG0LE_1LA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=010110 d1=010010 d1a=01 *)
Lemma sbc7_833_14 : ~halts (TM_from_str "1RB---_1LC1RC_1RF0LD_0LE0RF_1LC0RC_0RG0RG_0RA0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E G C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.
