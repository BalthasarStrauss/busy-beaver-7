(* SBC7_10352.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10352) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10352_00 : ~halts (TM_from_str "1RB1LG_1LC0RA_1RG0LD_1LE1LA_0RB0LF_0LC1RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1LG0RD_1RE1RA_0LB0RF_0RC1LB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10352_01 : ~halts (TM_from_str "1RB1LG_1LC0RA_1RG0LD_1LE1LA_0RD0LF_0LC0RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1LG0RD_1RE1RA_0LD0RF_0RC0LD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10352_02 : ~halts (TM_from_str "1RB1LG_1LC0RA_1RG0LD_1LE1LA_0RD0LF_0LC0RF_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1LG0RD_1RE1RA_0LD0RF_0RC0LF_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10352_03 : ~halts (TM_from_str "1RB1LG_1LC0RA_1RG0LD_1LE1LA_0RD0LF_0LC1RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1LG0RD_1RE1RA_0LD0RF_0RC1LB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10352_04 : ~halts (TM_from_str "1RB1LG_1LC0RA_1RG0LD_1LE1LA_1LF0LF_0LC1RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1LG0RD_1RE1RA_1RF0RF_0RC1LB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10352_05 : ~halts (TM_from_str "1RB1LG_1LC0RA_1RG0LD_1LE1LA_1RB0LF_0LC1RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1LG0RD_1RE1RA_1LB0RF_0RC1LB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10352_06 : ~halts (TM_from_str "1RB1LG_1LC0RA_1RG0LD_1LE1LA_1RC0LF_0LC1RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1LG0RD_1RE1RA_1LC0RF_0RC1LB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10352_07 : ~halts (TM_from_str "1RB1LG_1LC0RA_1RG0LD_1LE1LA_1RF0LF_0LC1RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1LG0RD_1RE1RA_1LF0RF_0RC1LB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10352_08 : ~halts (TM_from_str "1RB1LG_1LC0RA_1RG0LD_1LE1LG_0LF0LF_0LC1RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1LG0RD_1RE1RG_0RF0RF_0RC1LB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10352_09 : ~halts (TM_from_str "1RB1LG_1LC0RA_1RG0LD_1LE1LG_0RB0LF_0LC1RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1LG0RD_1RE1RG_0LB0RF_0RC1LB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10352_10 : ~halts (TM_from_str "1RB1LG_1LC0RA_1RG0LD_1LE1LG_1RB0LF_0LC1RB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LA_1LG0RD_1RE1RG_1LB0RF_0RC1LB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=00 qR=00 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10352_11 : ~halts (TM_from_str "1RB1LG_1LC0RB_0LD1LA_0RE1LF_1RB0LC_0LE---_1LD0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LB_0RD1RA_0LE1RF_1LB0RC_0RE---_1RD0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D E [0;0] [0;0] [1;0] [0;0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000 d1=100 d1a=1 *)
Lemma sbc7_10352_12 : ~halts (TM_from_str "1RB1LG_1LC0RB_0RD1LA_1LF0RE_1RD0LA_0LG0LD_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B B (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0;0] [1;0;0] [1;1;1] [1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000 d1=001 d1a=001 *)
Lemma sbc7_10352_13 : ~halts (TM_from_str "1RB1LG_1LC0RB_0RD1LA_1LF1RE_0RD1LC_0LG---_0LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B B (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0;0] [0;0;1] [1;1;1] [0;0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=000 d1=001 d1a=001 *)
Lemma sbc7_10352_14 : ~halts (TM_from_str "1RB1LG_1LC0RB_0RD1LA_1RF1RE_0RD1LC_0LG---_0LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B B (@nil Sym) (@nil Sym) (@nil Sym) (@nil Sym) [0;0;0] [0;0;1] [1;1;1] [0;0;1] [0;0;0] 15000%N. Qed.
