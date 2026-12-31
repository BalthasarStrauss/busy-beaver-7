(* SBC7_11447.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11447) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11447_00 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LD---_1RF0LE_1LD1LE_1RA0RA_0RF1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11447_01 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LD---_1RF0LE_1LD1LE_1RA0RA_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11447_02 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LD---_1RF0LE_1LD1LE_1RA0RA_0RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11447_03 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LD---_1RF0LE_1LD1LF_1LD0RA_0RF0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11447_04 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LD---_1RF0LE_1LD1LF_1LD0RA_0RF0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11447_05 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LD---_1RF0LE_1LD1LF_1LD0RA_0RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11447_06 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LD---_1RF0LE_1LD1LF_1LD0RA_0RF1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11447_07 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LD---_1RF0LE_1LD1LF_1LD0RA_0RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11447_08 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LD---_1RF1LE_0LD0LF_0RA1LB_0LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11447_09 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LD---_1RF1LE_0LD0LF_0RA1LB_0LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11447_10 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LD---_1RF1LE_0LD0LF_0RA1LD_0LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11447_11 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LD---_1RF1LE_0LD0LF_0RA1LD_0LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11447_12 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LD---_1RF1LE_0LD0LF_0RA1LF_0LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11447_13 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LD---_1RF1LE_0LD0LF_0RA1LF_0LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=010011 d1=010010 d1a=- *)
Lemma sbc7_11447_14 : ~halts (TM_from_str "1RB1RD_1RC0RG_0LD0LD_0LF0RE_1LC---_1LG1LA_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC0LG_0RD0RD_0RF0LE_1RC---_1RG1RA_0LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A E D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;0;1;1] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
