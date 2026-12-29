(* SBC7_1647.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1647) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1647_00 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LF0LD_1LE---_0LC0RA_1RE0LC_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1647_01 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LF0LD_1LE---_0LC0RA_1RE0LC_0RE1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1647_02 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LF0LD_1LE---_0LC0RA_1RE0LG_0RE0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1647_03 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LF0LD_1LE---_0LC0RA_1RE0LG_0RE0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1647_04 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LF0LD_1LE---_0LC0RA_1RE0LG_0RE1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_1647_05 : ~halts (TM_from_str "1RB0LB_1LC0RG_1LF0RD_0LE1LE_0LC---_0LG0LD_1RA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1RF0LD_0RE1RE_0RC---_0RG0RD_1LA1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C E (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [0;0;1;1;0;1] [0;1;1;0;1;1] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_1647_06 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RA0LD_0LE1LD_0LF---_1RF0LG_0RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_1647_07 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RA0LD_0LE1LD_0LF---_1RF1RB_0RA1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=101101 d1=111101 d1a=- *)
Lemma sbc7_1647_08 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RB0LD_1LE---_1LF1RA_1LB0LF_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_1RC0LG_1LB0RD_1RE---_1RF1LA_1RB0RF_0LA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;1;1;0;1] [1;1;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=111110 d1=111111 d1a=1111 *)
Lemma sbc7_1647_09 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RB1RD_0RC1RE_1LF0RE_1RC0LA_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A D C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1647_10 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RD0LB_1RE1LD_0RA1RF_0LB0RE_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1647_11 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RD0LB_1RE1LD_0RA1RF_1LB0RE_---1RE") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1647_12 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RD0LB_1RE1LD_0RA1RF_1RE0RE_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1647_13 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RD0LB_1RE1LD_0RA1RF_1RE0RE_1LE---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1647_14 : ~halts (TM_from_str "1RB0LB_1LC0RG_1RD0LB_1RE1LD_1RA1RF_1RE0RE_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
