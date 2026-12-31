(* SBC7_10563.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10563) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_10563_00 : ~halts (TM_from_str "1RB1RA_1LC1RD_---1LD_1RE1RF_0LE0RA_1LC0LG_1LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_10563_01 : ~halts (TM_from_str "1RB1RA_1LC1RD_---1LD_1RE1RF_0LG0RA_1LC0LG_1LA1LF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100010 d1=100110 d1a=1001 *)
Lemma sbc7_10563_02 : ~halts (TM_from_str "1RB1RA_1LC1RD_0LE0RD_0RF0LB_1RF0LA_1RG---_0RB0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E G F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;0;1;0] [1;0;0;1;1;0] [0;1;0;0;1;0] [1;0;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10563_03 : ~halts (TM_from_str "1RB1RA_1LC1RD_0RA1LD_0LE1LG_1LF0RC_0LC0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LD_0LA1RD_0RE1RG_1RF0LC_0RC0RD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10563_04 : ~halts (TM_from_str "1RB1RA_1LC1RD_0RA1LD_0LE1LG_1LF0RC_1RE0LD_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LA_1RC1LD_0LA1RD_0RE1RG_1RF0LC_1LE0RD_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10563_05 : ~halts (TM_from_str "1RB1RA_1LC1RD_1LA0LC_1RE1LA_0RF1LA_0RD0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;1;1] [0;0;0] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10563_06 : ~halts (TM_from_str "1RB1RA_1LC1RD_1LA0LC_1RE1LA_0RF1LA_0RD1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [1;1;1] [0;0;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10563_07 : ~halts (TM_from_str "1RB1RA_1LC1RD_1LA0LC_1RE1LA_0RF1LA_0RD1RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;1;1] [0;0;0] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10563_08 : ~halts (TM_from_str "1RB1RA_1LC1RD_1LA0LC_1RE1LA_0RF1LB_0RD0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [1;1;1] [0;0;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10563_09 : ~halts (TM_from_str "1RB1RA_1LC1RD_1LA0LC_1RE1LA_0RF1LB_0RD1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [1;1;1] [0;0;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10563_10 : ~halts (TM_from_str "1RB1RA_1LC1RD_1LA0LC_1RE1LA_0RF1LB_0RD1RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;1;1] [0;0;0] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10563_11 : ~halts (TM_from_str "1RB1RA_1LC1RD_1LA0LC_1RE1LA_0RF1LD_0RD0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [1;1;1] [0;0;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10563_12 : ~halts (TM_from_str "1RB1RA_1LC1RD_1LA0LC_1RE1LA_0RF1LD_0RD1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C D F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;0;1] [1;1;1] [0;0;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10563_13 : ~halts (TM_from_str "1RB1RA_1LC1RD_1LA0LC_1RE1LA_0RF1LD_0RD1RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;1;1] [0;0;0] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100 d1=111 d1a=111 *)
Lemma sbc7_10563_14 : ~halts (TM_from_str "1RB1RA_1LC1RD_1LA0LC_1RE1LA_0RF1RA_0RD0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C E D (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;0;0] [1;1;1] [0;0;0] [1;1;1] [0;0] 15000%N. Qed.
