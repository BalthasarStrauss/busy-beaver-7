(* SBC7_7844.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7844) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7844_00 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD0LD_1RA1LD_0RB0RF_1RG0RB_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_7844_01 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD0RB_1LA0LC_0LD0RF_0RG1RB_---0LA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_7844_02 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD0RB_1LA0LC_0LD0RF_0RG1RB_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_7844_03 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD0RB_1LA0LC_0LD0RF_0RG1RB_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_7844_04 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD0RB_1LA0LC_0LD0RF_1RG1RB_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_7844_05 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD0RB_1LA0LC_0LD0RF_1RG1RB_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_7844_06 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD0RB_1LA0LC_0LD0RF_1RG1RB_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_7844_07 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD0RB_1LA0LC_0LG0RF_0RG1RB_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_7844_08 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD0RB_1LA0LC_0LG0RF_0RG1RB_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_7844_09 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD0RB_1LA0LC_0LG0RF_1RG1RB_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_7844_10 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD0RB_1LA0LC_0RD0RF_0RG1RB_---1LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_7844_11 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD0RB_1LA0LC_1LD0RF_0RG1RB_---1RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_7844_12 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD0RB_1LA0LC_1LD0RF_0RG1RB_---1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_7844_13 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD0RB_1LA0LC_1LD0RF_0RG1RB_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=010 d1a=- *)
Lemma sbc7_7844_14 : ~halts (TM_from_str "1RB1LC_1RC1RE_1LD0RB_1LA0LC_1LD0RF_1RG1RB_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [0;1;0] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.
