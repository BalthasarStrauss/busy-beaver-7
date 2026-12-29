(* SBC7_5766.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5766) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5766_00 : ~halts (TM_from_str "1RB0RE_0LC1RC_1RE1LD_0LB0LF_1RA1RG_1RB0LC_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5766_01 : ~halts (TM_from_str "1RB0RE_0LC1RC_1RE1LD_0LB0LF_1RA1RG_1RB0RD_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5766_02 : ~halts (TM_from_str "1RB0RE_0LC1RC_1RE1LD_0LB0LF_1RA1RG_1RB0RD_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_5766_03 : ~halts (TM_from_str "1RB0RE_0LC1RC_1RE1LD_0LE0LF_1RA1RG_0LE0LC_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_5766_04 : ~halts (TM_from_str "1RB0RE_0LC1RC_1RE1LD_0LE0LF_1RA1RG_1RB0LC_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_5766_05 : ~halts (TM_from_str "1RB0RE_0LC1RC_1RE1LD_0LE0LF_1RA1RG_1RB0LC_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D A B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5766_06 : ~halts (TM_from_str "1RB0RE_0LC1RC_1RE1LD_1LB0LC_1RB1RF_1RA0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_5766_07 : ~halts (TM_from_str "1RB0RE_0LC1RC_1RE1LD_1LB0LC_1RB1RF_1RA1RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5766_08 : ~halts (TM_from_str "1RB0RE_0LC1RC_1RE1LD_1LB0LC_1RB1RF_1RA1RG_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_5766_09 : ~halts (TM_from_str "1RB0RE_0LC1RC_1RE1LD_1LB1RF_1RB1RG_---0LG_1RA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111011 d1=111111 d1a=11111 *)
Lemma sbc7_5766_10 : ~halts (TM_from_str "1RB0RE_0LC1RD_0LE0LD_1RE0LF_1RA0RG_1RD0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D D E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=11 *)
Lemma sbc7_5766_11 : ~halts (TM_from_str "1RB0RE_0LC1RD_0LE0LD_1RE0LF_1RA0RG_1RD1RC_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011111 d1=111111 d1a=11 *)
Lemma sbc7_5766_12 : ~halts (TM_from_str "1RB0RE_0LC1RD_0LE0LD_1RE0LF_1RA1RG_1RD0RG_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_5766_13 : ~halts (TM_from_str "1RB0RE_0LC1RD_0LE0LD_1RE1LF_1RA0RG_1RB0LC_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110111 d1=111111 d1a=1 *)
Lemma sbc7_5766_14 : ~halts (TM_from_str "1RB0RE_0LC1RD_0LE0LD_1RE1LF_1RA1RG_1RB0LC_1LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F B A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;0;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1] [1;1;1] 15000%N. Qed.
