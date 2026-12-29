(* SBC7_686.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 686) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_686_00 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0RD_1RF0LE_0RB1RA_0RG0LE_1LB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_686_01 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0RD_1RF0LE_0RB1RA_0RG1LC_0LB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_686_02 : ~halts (TM_from_str "1RB---_1LC0RF_0LD0RD_1RF0LE_0RB1RA_0RG1LC_1LB1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_686_03 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LC_1RD1RE_1RG1RB_1LD0RD_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_686_04 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LD_0LE0RA_1LF0LD_0RG1LC_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RD_0RE0LA_1RF0RD_0LG1RC_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_686_05 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LD_0LE0RA_1LF0LD_0RG1LC_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RD_0RE0LA_1RF0RD_0LG1RC_1LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_686_06 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LD_0LE0RA_1LF0LD_1RG1LC_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RD_0RE0LA_1RF0RD_1LG1RC_0RD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1010 d1a=1 *)
Lemma sbc7_686_07 : ~halts (TM_from_str "1RB---_1LC0RF_0LD1LD_1LE0RF_0LF0LB_1RG0LD_0RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LF_0RD1RD_1RE0LF_0RF0RB_1LG0RD_0LD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;0;1;0] [1;0;1;0] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_686_08 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0LD_0LB0RD_1RE1RA_0RG0RA_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_686_09 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0LD_0LB0RD_1RE1RA_0RG0RA_1RB1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_686_10 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0LD_0LB0RD_1RF0RD_0RG0RA_1RB1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_686_11 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0LD_0LB0RD_1RF1LC_0RG0RA_1RB1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_686_12 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0LD_0LB1LC_1RE1RA_0RG0RA_1RB1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_686_13 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0LD_0LB1LC_1RF0RD_0RG0RA_1RB1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_686_14 : ~halts (TM_from_str "1RB---_1LC0RF_0LE0LD_0LB1LC_1RF1LC_0RG0RA_1RB1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
