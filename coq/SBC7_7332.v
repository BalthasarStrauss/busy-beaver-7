(* SBC7_7332.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7332) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7332_00 : ~halts (TM_from_str "1RB1LB_1RC---_1LD0LC_1RF1LE_0LG0LC_1RC0RD_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC---_1RD0RC_1LF1RE_0RG0RC_1LC0LD_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_7332_01 : ~halts (TM_from_str "1RB1LB_1RC---_1LD0LE_1RF1LE_0LG0LC_1RC0RD_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC---_1RD0RE_1LF1RE_0RG0RC_1LC0LD_0RA0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7332_02 : ~halts (TM_from_str "1RB1LB_1RC---_1LD0RD_0LE0RD_1RF1LG_0RC0LD_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC---_1RD0LD_0RE0LD_1LF1RG_0LC0RD_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_7332_03 : ~halts (TM_from_str "1RB1LB_1RC---_1LD0RF_1LE0LD_0RA0LF_1LD1RG_0LG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC---_1RD0LF_1RE0RD_0LA0RF_1RD1LG_0RG0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7332_04 : ~halts (TM_from_str "1RB1LB_1RC---_1LD0RF_1RG1LE_0RF0RA_0RG0LF_0LC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_7332_05 : ~halts (TM_from_str "1RB1LB_1RC---_1RD0RC_1LE1RG_0RA1LF_1RE0LD_0RF0RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C B (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7332_06 : ~halts (TM_from_str "1RB1LB_1RC0LA_0RD1LE_1LA---_1RF1LE_1RB1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E G F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7332_07 : ~halts (TM_from_str "1RB1LB_1RC0LA_0RD1LF_1LE---_1RB1RG_1RE1LF_1RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7332_08 : ~halts (TM_from_str "1RB1LB_1RC0LA_0RD1RF_0LE0LD_0LA---_1LG0RC_0RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7332_09 : ~halts (TM_from_str "1RB1LB_1RC0LA_0RD1RF_0LE0LD_0LA---_1LG0RC_1RC1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G F C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7332_10 : ~halts (TM_from_str "1RB1LB_1RC0LA_1LB1RD_0LE---_1RF1LE_1RB1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7332_11 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1LC_0RE1RG_1RF1LA_0LE---_1RD0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_7332_12 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1LC_1LC1RE_0RF0RD_1RG1LA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7332_13 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1LC_1LC1RE_0RF0RD_1RG1LA_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7332_14 : ~halts (TM_from_str "1RB1LB_1RC0LA_1RD1LC_1LC1RE_1RF0RD_1RG0LA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
