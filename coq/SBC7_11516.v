(* SBC7_11516.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11516) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_11516_00 : ~halts (TM_from_str "1RB1RE_0LC0LE_0RE1RD_0RC---_1LF1RA_0LG0RB_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F C E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11516_01 : ~halts (TM_from_str "1RB1RE_0LC0LE_0RF1RD_0RE1LG_1LF1RC_0LA0RD_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11516_02 : ~halts (TM_from_str "1RB1RE_0LC0LE_0RG1RD_0RE---_1LF1RC_0LA0RB_0LA0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_11516_03 : ~halts (TM_from_str "1RB1RE_0LC0LE_0RG1RD_1LB---_0LF1RC_1LG1LA_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0RE_0LG1LD_1RB---_0RF1LC_1RG1RA_0LA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G F B (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_11516_04 : ~halts (TM_from_str "1RB1RE_0LC0LE_1LF1RD_1LB0RF_1RF0RG_1RA1RC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [1;0;1;0;1;0] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11516_05 : ~halts (TM_from_str "1RB1RE_0LC0LE_1RD1LB_0RA---_0RF0LB_1RG0RD_1RD0LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11516_06 : ~halts (TM_from_str "1RB1RE_0LC0LE_1RD1LB_0RA0LB_0RF---_1RG0RD_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11516_07 : ~halts (TM_from_str "1RB1RE_0LC0LE_1RD1LB_0RA0LB_0RF---_1RG0RD_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_11516_08 : ~halts (TM_from_str "1RB1RE_0LC0LE_1RD1RD_1LB0RF_1RF0RG_1RA1RC_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11516_09 : ~halts (TM_from_str "1RB1RE_0LC0LE_1RG1RD_1LA---_1RF1LB_1RA1RC_0LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11516_10 : ~halts (TM_from_str "1RB1RE_0LC0LE_1RG1RD_1LA---_1RF1LB_1RA1RC_1LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11516_11 : ~halts (TM_from_str "1RB1RE_0LC0LE_1RG1RD_1LA---_1RF1LB_1RA1RC_1LB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11516_12 : ~halts (TM_from_str "1RB1RE_0LC0LE_1RG1RD_1LB---_1RF1LB_1RA1RC_0LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11516_13 : ~halts (TM_from_str "1RB1RE_0LC0LE_1RG1RD_1LB---_1RF1LB_1RA1RC_1LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_11516_14 : ~halts (TM_from_str "1RB1RE_0LC0LE_1RG1RD_1LB---_1RF1LB_1RA1RC_1LB0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1] [1;1;1;1] 15000%N. Qed.
