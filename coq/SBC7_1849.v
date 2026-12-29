(* SBC7_1849.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1849) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1000 d1a=- *)
Lemma sbc7_1849_00 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LA1LD_0LE1RG_1LB---_0RD0RF_1RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;0;0] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1849_01 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LA1LD_1LE---_0RB0LG_1RG0LD_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1849_02 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LA1LD_1LE---_0RB0LG_1RG1RC_0LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1849_03 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LA1LD_1LE---_0RB0LG_1RG1RC_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1849_04 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LA1LD_1LE---_0RB0LG_1RG1RD_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1849_05 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LA1LD_1LE---_0RB0LG_1RG1RG_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1849_06 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LA1LD_1LE---_0RB0RG_1RE1RC_0RB1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1849_07 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LA1RD_0RE---_0RB0LC_1RG---_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1849_08 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LA1RD_0RE---_0RB0LC_1RG---_1LG0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1849_09 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LA1RD_0RE---_0RB0LG_1RG---_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1849_10 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LA1RD_0RE---_0RB1RC_1RG1LB_0LF0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1849_11 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LA1RD_0RE---_0RB1RC_1RG1LB_0LF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1849_12 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LA1RD_0RE0LC_0RB0LC_1RG---_1LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1849_13 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LA1RD_0RE0LC_0RB0LG_1RG---_1LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1849_14 : ~halts (TM_from_str "1RB0LC_0LC0RF_1LA1RD_0RE1LD_0RB0LC_1RG---_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
