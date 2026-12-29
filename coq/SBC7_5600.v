(* SBC7_5600.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5600) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5600_00 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RA0LB_1RE1LG_1LC0RF_1RD1RA_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5600_01 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RA0LB_1RE1LG_1LF0RF_1RD0LB_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5600_02 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RA0LB_1RE1RA_1RG0RF_0RG---_1LC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_5600_03 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RA0LD_1LB1RE_0LE0RF_1RG---_1LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1LA0RD_1RB1LE_0RE0LF_1LG---_1RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5600_04 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RA1LA_1RE1RA_0RF---_1RG0LA_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0RB_1LA1RA_1LE1LA_0LF---_1LG0RA_1RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5600_05 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RA1LB_1RG1RE_---0RF_1RD0RA_0RC0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5600_06 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RD0LB_---0RE_1RF1LA_1LB0RG_1RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5600_07 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RD0LB_0LA0RE_1RF0LB_1RD0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5600_08 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RD0LB_0LA0RE_1RF1RC_0LE0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5600_09 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RD0LB_0LA0RE_1RF1RC_1RD0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5600_10 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RD0LB_0LA0RE_1RF1RF_1RD0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5600_11 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RD0LB_0LA0RE_1RF1RG_1RD0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5600_12 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RD0LB_1RB0RE_1RF1LA_0RC0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5600_13 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RD0LB_1RE0RD_1LB0RF_1RG---_1RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5600_14 : ~halts (TM_from_str "1RB0RD_1LC0LB_1RD0LB_1RE0RD_1LC0RF_1RG---_1RC1LA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
