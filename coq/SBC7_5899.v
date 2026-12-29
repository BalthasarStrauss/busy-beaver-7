(* SBC7_5899.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5899) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5899_00 : ~halts (TM_from_str "1RB0RE_1LC---_1RA0LD_1LC0LG_1RF1RA_0RG0RF_0LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5899_01 : ~halts (TM_from_str "1RB0RE_1LC---_1RA0LD_1LC1LF_1RF1LF_0RC0RG_1RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5899_02 : ~halts (TM_from_str "1RB0RE_1LC---_1RA0LD_1LC1LF_1RF1LG_0RC0RG_1RE0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_5899_03 : ~halts (TM_from_str "1RB0RE_1LC---_1RA0LD_1LC1LF_1RF1RE_0RC0RG_1RE1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_5899_04 : ~halts (TM_from_str "1RB0RE_1LC---_1RA0LD_1LC1LF_1RF1RE_0RC1RG_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_5899_05 : ~halts (TM_from_str "1RB0RE_1LC---_1RA0LD_1LC1LF_1RF1RE_0RC1RG_1LD0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_5899_06 : ~halts (TM_from_str "1RB0RE_1LC---_1RA0LD_1LC1LF_1RF1RE_0RC1RG_1LG0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_5899_07 : ~halts (TM_from_str "1RB0RE_1LC---_1RA0LD_1LC1LG_1RF0LF_1RG1RF_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5899_08 : ~halts (TM_from_str "1RB0RE_1LC---_1RA0RD_0RE0LE_1LF1RG_1LC0RD_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5899_09 : ~halts (TM_from_str "1RB0RE_1LC---_1RA0RD_0RE0LE_1LF1RG_1LC0RD_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5899_10 : ~halts (TM_from_str "1RB0RE_1LC---_1RA0RD_1RA0LE_1LF1RG_1LD0LF_0LC0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_1LA0LD_1LA0RE_1RF1LG_1RD0RF_0RC0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_5899_11 : ~halts (TM_from_str "1RB0RE_1LC---_1RA0RD_1RA0LE_1LF1RG_1LD0LF_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC---_1LA0LD_1LA0RE_1RF1LG_1RD0RF_0RG0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_5899_12 : ~halts (TM_from_str "1RB0RE_1LC---_1RA1LD_0LB0RA_0RF0LG_1RC1RG_0LA0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B E B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] [0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_5899_13 : ~halts (TM_from_str "1RB0RE_1LC---_1RD0LB_0RA1LE_1RF1LE_0RC1RG_0LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=1 d0=10 d1=11 d1a=11 *)
Lemma sbc7_5899_14 : ~halts (TM_from_str "1RB0RE_1LC---_1RD0LC_1RE1LD_1LD1RF_1RA1RG_0RD1LA") c0.
Proof. solve_sbc7_vm 5000%N 1%nat D F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [1] 15000%N. Qed.
