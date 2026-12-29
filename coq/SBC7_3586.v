(* SBC7_3586.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3586) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=111 *)
Lemma sbc7_3586_00 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RE1LD_1LA---_1LG0RF_1RB1LC_1LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1LE1RD_1RA---_1RG0LF_1LB1RC_1RA0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_3586_01 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RE1LD_1LA0LD_1LD0RF_1RB0RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1LE1RD_1RA0RD_1RD0LF_1LB0LG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=111 *)
Lemma sbc7_3586_02 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RE1LD_1LA0LG_1LD0RF_1RB1LC_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1LE1RD_1RA0RG_1RD0LF_1LB1RC_1RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=100100 d1a=1001 *)
Lemma sbc7_3586_03 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RF0LD_0LE1RG_0RF0LB_1RD0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;1;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3586_04 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RF0LD_1LA0RC_0LC1LF_0LG---_1RA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LE_1LF0RD_1RA0LC_0RC1RF_0RG---_1LA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3586_05 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RF1LD_0RA0LD_0RF0LB_0LB0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3586_06 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RF1LD_0RA0LD_0RF0LE_0LB0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3586_07 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RF1LD_0RA0LD_0RF0LE_0LB0RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3586_08 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RF1LD_0RA0LD_0RF1LD_0LB0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3586_09 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RF1LD_0RA1RB_0RF0LE_0LB0RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3586_10 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RF1LD_0RA1RB_0RF0RG_0LB0RA_0LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3586_11 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RF1LD_0RA1RF_0RF0RG_0LB0RA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3586_12 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RF1LD_0RA1RF_0RF0RG_0LB0RA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3586_13 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RF1LD_0RA1RF_0RF0RG_0LB0RA_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_3586_14 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RF1LD_0RA1RF_0RF1RG_0LB0RA_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
