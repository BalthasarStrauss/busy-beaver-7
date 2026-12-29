(* SBC7_1848.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1848) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1848_00 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LA0LD_0RE---_1RC0RG_1RE1RC_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1848_01 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LA0LD_1LE---_0RB0LG_1RG1LB_1LB0RE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1848_02 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LA0LD_1LE---_0RB0LG_1RG1RC_0LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1848_03 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LA0LD_1LE0RE_1RF0LC_1RD1LG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1848_04 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LA0LD_1LE1RC_0RB0LG_1RG---_0LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1848_05 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LA0LD_1RE---_1LB0RF_1RG0LE_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1848_06 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LA0RD_0LE---_1RC0RG_1RE0RD_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1848_07 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LA0RD_0LE---_1RC0RG_1RE1RC_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1848_08 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LA0RD_0RE---_1LB0LE_1RG0RB_1RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1848_09 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LA0RD_1LE---_0LC0RG_1RE0RD_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1848_10 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LA0RD_1LE---_0LC0RG_1RE1RC_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1848_11 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LA0RD_1RE0LF_0RB0LD_1RG---_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1848_12 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LA0RD_1RE1LB_0RB0LD_1RG---_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1848_13 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LA0RD_1RE1LB_0RB0LD_1RG---_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1000 d1a=- *)
Lemma sbc7_1848_14 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LA1LD_0LE1RG_1LB---_0RD0RF_1RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
