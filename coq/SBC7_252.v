(* SBC7_252.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 252) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_252_00 : ~halts (TM_from_str "1RB---_0LC1RB_0LG0RD_1RE0LB_0RF0LB_1LC0LA_1RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LB_0RG0LD_1LE0RB_0LF0RB_1RC0RA_1LE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_252_01 : ~halts (TM_from_str "1RB---_0LC1RB_1LE0LD_1RA1LC_1RF1RE_0RG0LE_1RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_252_02 : ~halts (TM_from_str "1RB---_0LC1RB_1LE0LD_1RA1LC_1RF1RE_0RG0LG_1RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_252_03 : ~halts (TM_from_str "1RB---_0LC1RB_1LE0LD_1RA1LC_1RF1RE_0RG1RF_1RD0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_252_04 : ~halts (TM_from_str "1RB---_0LC1RB_1LE0LD_1RA1LC_1RF1RE_0RG1RF_1RD1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_252_05 : ~halts (TM_from_str "1RB---_0LC1RB_1LE1LD_1LB1RE_0RD1LF_0LA0LG_0RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LB_1RE1RD_1RB1LE_0LD1RF_0RA0RG_0LE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_252_06 : ~halts (TM_from_str "1RB---_0LC1RB_1RE1LD_0LB0RE_0RF0LA_0RG0RE_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_252_07 : ~halts (TM_from_str "1RB---_0LC1RB_1RE1LD_0LB0RE_0RF0LA_0RG0RE_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_252_08 : ~halts (TM_from_str "1RB---_0LC1RB_1RE1LD_0LB1LE_0RF0LA_0RG0RE_1LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_252_09 : ~halts (TM_from_str "1RB---_0LC1RB_1RE1LD_0LB1LE_0RF0LA_0RG0RE_1RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100001 d1=100101 d1a=1001 *)
Lemma sbc7_252_10 : ~halts (TM_from_str "1RB---_0LC1RC_0LG0LD_0RE1LB_0RF0RD_1LB1RG_1RD1RA") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;0;0;0;1] [1;0;0;1;0;1] [0;0;1;0;0;1] [1;0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_252_11 : ~halts (TM_from_str "1RB---_0LC1RC_0RD0LB_1LE1RG_0LF0RC_1RC1LE_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_252_12 : ~halts (TM_from_str "1RB---_0LC1RC_1LD1LD_1RE0LB_1RG0RF_0RE0RG_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D E G (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_252_13 : ~halts (TM_from_str "1RB---_0LC1RC_1LE0RD_0RB1RC_1LF1LE_1RC1LG_0LE0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LC_1RE0LD_0LB1LC_1RF1RE_1LC1RG_0RE0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_252_14 : ~halts (TM_from_str "1RB---_0LC1RC_1LG1LD_0LE0LB_0RF0LB_1LB1RE_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0RC1LC_1RG1RD_0RE0RB_0LF0RB_1RB1LE_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
