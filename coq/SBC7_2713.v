(* SBC7_2713.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2713) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2713_00 : ~halts (TM_from_str "1RB0LD_1LC---_1RE1RD_1RF1LE_0LD1RA_0RC1LG_0RC0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2713_01 : ~halts (TM_from_str "1RB0LD_1LC---_1RE1RD_1RF1LE_0LD1RA_0RC1LG_0RG0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E C F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2713_02 : ~halts (TM_from_str "1RB0LD_1LC---_1RF0LD_0LE1LC_1RA1RG_1RE1LF_1RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2713_03 : ~halts (TM_from_str "1RB0LD_1LC---_1RF0LD_0RE1LC_1RA1RG_1RE1LF_1RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2713_04 : ~halts (TM_from_str "1RB0LD_1LC---_1RF0LD_1LE1LB_0RD0LG_0RG0RF_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC---_1LF0RD_1RE1RB_0LD0RG_0LG0LF_0RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2713_05 : ~halts (TM_from_str "1RB0LD_1LC---_1RF0LD_1LE1LB_1LC0LG_0RG0RF_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC---_1LF0RD_1RE1RB_1RC0RG_0LG0LF_0RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2713_06 : ~halts (TM_from_str "1RB0LD_1LC---_1RF0LD_1LE1LB_1LC0LG_1RE0RF_0LA0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC---_1LF0RD_1RE1RB_1RC0RG_1LE0LF_0RA0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2713_07 : ~halts (TM_from_str "1RB0LD_1LC---_1RF0LD_1LE1LB_1LC0LG_1RE0RF_0LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC---_1LF0RD_1RE1RB_1RC0RG_1LE0LF_0RA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_2713_08 : ~halts (TM_from_str "1RB0LD_1LC---_1RF0RA_0LE1LA_1RC1LA_1RG0RF_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2713_09 : ~halts (TM_from_str "1RB0LD_1LC---_1RF0RA_0LE1RD_1RC1LA_1RG0RF_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_2713_10 : ~halts (TM_from_str "1RB0LD_1LC---_1RG0LD_1LE1LB_1LF1RF_1RF0RG_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2713_11 : ~halts (TM_from_str "1RB0LD_1LC---_1RG1RD_1LF1RE_0RF1RA_0LC0RG_0RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_2713_12 : ~halts (TM_from_str "1RB0LD_1LC0LA_---1RA_1LD1LE_1LF1LB_1RG0RG_0RD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RA_---1LA_1RD1RE_1RF1RB_1LG0LG_0LD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2713_13 : ~halts (TM_from_str "1RB0LD_1LC0LA_0LE1RB_0LE1LF_1RF1LG_0RG---_1LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC0RA_0RE1LB_0RE1RF_1LF1RG_0LG---_1RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=111010 d1=101010 d1a=- *)
Lemma sbc7_2713_14 : ~halts (TM_from_str "1RB0LD_1LC0LA_0RD0LB_1RB1RE_0RF---_1RG1RF_0RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B G E (@nil Sym) (@nil Sym) [0;1;0;1] (@nil Sym) [1;1;1;0;1;0] [1;0;1;0;1;0] [0;1;0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.
