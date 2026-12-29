(* SBC7_2480.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2480) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_2480_00 : ~halts (TM_from_str "1RB0LD_0LC---_1RE1RD_0RC1LG_1RF1RA_1LE0LD_1RC0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2480_01 : ~halts (TM_from_str "1RB0LD_0LC---_1RF0LD_0LE1LC_1RA1RG_1RE1LF_1RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2480_02 : ~halts (TM_from_str "1RB0LD_0LC---_1RF0LD_0RE1LC_1RA1RG_1RE1LF_1RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2480_03 : ~halts (TM_from_str "1RB0LD_0LC---_1RF0LD_0RE1LG_1LF0RC_1RA0RD_1RE1LF") c0.
Proof. solve_sbc7_vm 5000%N 6%nat G F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2480_04 : ~halts (TM_from_str "1RB0LD_0LC---_1RF0LD_1LE0RC_1LC0LB_1LA0RG_1RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC---_1LF0RD_1RE0LC_1RC0RB_1RA0LG_1LF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2480_05 : ~halts (TM_from_str "1RB0LD_0LC---_1RF0LD_1LE0RC_1LC0LB_1LA0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC---_1LF0RD_1RE0LC_1RC0RB_1RA0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2480_06 : ~halts (TM_from_str "1RB0LD_0LC---_1RF0LD_1LE0RC_1LC0LB_1LG0RF_1RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC---_1LF0RD_1RE0LC_1RC0RB_1RG0LF_1LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2480_07 : ~halts (TM_from_str "1RB0LD_0LC---_1RF0LD_1LE0RG_1LC0LB_1LA0RG_1RF0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC---_1LF0RD_1RE0LG_1RC0RB_1RA0LG_1LF0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2480_08 : ~halts (TM_from_str "1RB0LD_0LC---_1RF0LD_1LE0RG_1LC0LB_1LA0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_0RC---_1LF0RD_1RE0LG_1RC0RB_1RA0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_2480_09 : ~halts (TM_from_str "1RB0LD_0LC---_1RF0LD_1LE1LC_0RF1RA_1RG1RF_1LG1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2480_10 : ~halts (TM_from_str "1RB0LD_0LC---_1RF0LD_1LE1LC_1RA1RG_1RE1LF_1RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2480_11 : ~halts (TM_from_str "1RB0LD_0LC---_1RF1RD_0RE0RB_1LF1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2480_12 : ~halts (TM_from_str "1RB0LD_0LC---_1RG0LD_1RE1LC_1RF0RF_1RA1RE_1RF1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111010 d1=111110 d1a=1111 *)
Lemma sbc7_2480_13 : ~halts (TM_from_str "1RB0LD_0LC---_1RG0LD_1RE1LE_1RF0LA_0RC0LF_1RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;1;0;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_2480_14 : ~halts (TM_from_str "1RB0LD_0LC---_1RG1LD_1RE1LF_1RA0RE_1RC0LF_0RC0RA") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G C (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0] [1;1] [0;0] [1;1] [0] 15000%N. Qed.
