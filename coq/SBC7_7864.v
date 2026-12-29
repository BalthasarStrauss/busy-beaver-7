(* SBC7_7864.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7864) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_7864_00 : ~halts (TM_from_str "1RB1LD_0LC0RE_1LA1RC_1LE0LA_1LF0RF_1LG1RE_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LE_1RA1LC_1RE0RA_1RF0LF_1RG1LE_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C A D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_7864_01 : ~halts (TM_from_str "1RB1LD_0LC0RE_1LD1LC_1RB0LB_0RA1RF_1LC0RG_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LE_1RD1RC_1LB0RB_0LA1LF_1RC0LG_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7864_02 : ~halts (TM_from_str "1RB1LD_0LC0RE_1RD0RB_1LA0RG_1LF1RF_1RE0RC_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_7864_03 : ~halts (TM_from_str "1RB1LD_0LC0RE_1RE0LD_0RB1LG_0RF---_1RA1RD_0LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7864_04 : ~halts (TM_from_str "1RB1LD_0LC0RE_1RE0LD_1LA0LD_1RD1RF_---0RG_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7864_05 : ~halts (TM_from_str "1RB1LD_0LC0RE_1RE0RD_1LA0LD_1RD1RF_---0RG_1RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7864_06 : ~halts (TM_from_str "1RB1LD_0LC0RE_1RE1LD_0LC0RG_0RF---_1LB1RG_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7864_07 : ~halts (TM_from_str "1RB1LD_0LC0RE_1RE1LD_0LC0RG_0RF---_1LD1RG_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7864_08 : ~halts (TM_from_str "1RB1LD_0LC0RE_1RE1LD_0LC1LE_0RF---_1RA1RG_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7864_09 : ~halts (TM_from_str "1RB1LD_0LC0RE_1RE1LD_0LC1LE_0RF---_1RA1RG_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7864_10 : ~halts (TM_from_str "1RB1LD_0LC0RE_1RE1LD_0LC1LG_0RF0LA_1RA1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7864_11 : ~halts (TM_from_str "1RB1LD_0LC0RE_1RE1LD_0LC1RG_0RF---_1LB1RG_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7864_12 : ~halts (TM_from_str "1RB1LD_0LC0RE_1RE1LD_0LC1RG_0RF---_1LD1RG_0RB0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1000 d1=1110 d1a=111 *)
Lemma sbc7_7864_13 : ~halts (TM_from_str "1RB1LD_0LC0RF_0RC1LD_0LE---_1LF0LB_1LG0RG_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LF_0LC1RD_0RE---_1RF0RB_1RG0LG_1RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;1;1;0] [0;1;0;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_7864_14 : ~halts (TM_from_str "1RB1LD_0LC0RF_0RG1RD_0LE0RD_1LA0LE_1RC---_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RD_0RC0LF_0LG1LD_0RE0LD_1RA0RE_1LC---_1LB0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [0;0] 15000%N. Qed.
