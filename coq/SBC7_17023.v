(* SBC7_17023.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17023) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17023_00 : ~halts (TM_from_str "1RB1RE_0RC0RF_1LD1RB_0LE0RB_0RF0LC_1RA0RG_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17023_01 : ~halts (TM_from_str "1RB1RE_0RC0RF_1LD1RB_0LE0RB_0RF0LC_1RA1RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17023_02 : ~halts (TM_from_str "1RB1RE_0RC0RF_1LD1RB_0LE0RG_0RF0LC_1RA0RD_---0RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17023_03 : ~halts (TM_from_str "1RB1RE_0RC0RF_1LD1RB_0LE1LG_0RF0LC_1RA0RF_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17023_04 : ~halts (TM_from_str "1RB1RE_0RC0RF_1LD1RB_0LE1LG_0RF0LC_1RA0RF_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_17023_05 : ~halts (TM_from_str "1RB1RE_0RC0RF_1LD1RB_0LE1LG_0RF0LC_1RA0RF_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D F E [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17023_06 : ~halts (TM_from_str "1RB1RE_0RC0RF_1LD1RF_0LA0RB_0LB1RG_0LE1RE_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17023_07 : ~halts (TM_from_str "1RB1RE_0RC0RF_1LD1RG_0LA0RB_0LB---_0LE---_0RD1RB") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17023_08 : ~halts (TM_from_str "1RB1RE_0RC0RF_1LD1RG_0LA0RB_0LB---_0LE1RA_0RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17023_09 : ~halts (TM_from_str "1RB1RE_0RC0RF_1LD1RG_0LA0RB_0LB0LC_0LE---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17023_10 : ~halts (TM_from_str "1RB1RE_0RC0RF_1LD1RG_0LA0RB_0LB0RD_0LE---_0RD1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17023_11 : ~halts (TM_from_str "1RB1RE_0RC0RF_1LD1RG_0LA0RB_0LB0RD_0LE---_1LA0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17023_12 : ~halts (TM_from_str "1RB1RE_0RC0RF_1LD1RG_0LA0RB_0LB0RD_0LE---_1LA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17023_13 : ~halts (TM_from_str "1RB1RE_0RC0RF_1LD1RG_0LA0RB_0LB0RD_0LE---_1LA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17023_14 : ~halts (TM_from_str "1RB1RE_0RC0RF_1LD1RG_0LA0RB_0LB0RD_0LE---_1LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
