(* SBC7_083.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 83) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_083_00 : ~halts (TM_from_str "1RB---_1LC0LB_1LA1LD_1RE1LD_0RG1RF_1LC0RE_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_083_01 : ~halts (TM_from_str "1RB---_1LC0LB_1LA1RD_1RE1LD_0RG1RF_1LC0RE_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_083_02 : ~halts (TM_from_str "1RB---_1LC0LB_1RD0LB_1RE0RD_1LC0RF_0RG1RA_0LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_083_03 : ~halts (TM_from_str "1RB---_1LC0LB_1RD1LB_0LG0RE_1RB1RF_1RA0RG_1RE0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=100000 d1=101010 d1a=10101 *)
Lemma sbc7_083_04 : ~halts (TM_from_str "1RB---_1LC0LB_1RF0LD_1LE1LB_0RD0LG_1RG0RF_1RA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RB_1LF0RD_1RE1RB_0LD0RG_1LG0LF_1LA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat G C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0;0;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1] [0;0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_083_05 : ~halts (TM_from_str "1RB---_1LC0LB_1RF0RD_0RF1LE_0LB0LB_1LE0RG_1RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_083_06 : ~halts (TM_from_str "1RB---_1LC0LB_1RF0RD_0RF1LE_0LB1RC_1LD0RG_1RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B G D (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_083_07 : ~halts (TM_from_str "1RB---_1LC0LC_0LD0RD_1RF1LE_0LF1LA_0RG0LC_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0RD0LD_1LF1RE_0RF1RA_0LG0RC_1RC1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_083_08 : ~halts (TM_from_str "1RB---_1LC0LC_0LF0RD_1RG1LE_1LF1LA_0LD0RB_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0RF0LD_1LG1RE_1RF1RA_0RD0LB_0LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_083_09 : ~halts (TM_from_str "1RB---_1LC0LC_0LF1LD_1RE0LF_1LG1RC_0LG0RF_0RD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_0RF1RD_1LE0RF_1RG1LC_0RG0LF_0LD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_083_10 : ~halts (TM_from_str "1RB---_1LC0LC_1LE1RD_1LF0RE_0RC0LA_1LB0LG_0LF0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RC_1RE1LD_1RF0LE_0LC0RA_1RB0RG_0RF0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat D F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_083_11 : ~halts (TM_from_str "1RB---_1LC0LC_1RD0LB_0LG0RE_1RF1RA_0RD0RF_1RB0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_083_12 : ~halts (TM_from_str "1RB---_1LC0LD_0LA1LD_0RD1LE_0LF0LB_1RG0RF_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_0RA1RD_0LD1RE_0RF0RB_1LG0LF_0LC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_083_13 : ~halts (TM_from_str "1RB---_1LC0LD_0LA1LD_0RD1LE_1LF0LB_0RG0RG_0RC1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_0RA1RD_0LD1RE_1RF0RB_0LG0LG_0LC1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_083_14 : ~halts (TM_from_str "1RB---_1LC0LD_0LA1LD_1LE1LG_0RF0RF_0RC1RF_1LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RD_0RA1RD_1RE1RG_0LF0LF_0LC1LF_1RE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F D B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
