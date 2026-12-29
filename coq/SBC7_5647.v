(* SBC7_5647.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5647) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_5647_00 : ~halts (TM_from_str "1RB0RD_1LC1LF_1LE0LD_1LE1RA_0RA---_0LG1RG_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RF_1RE0RD_1RE1LA_0LA---_0RG1LG_1RB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5647_01 : ~halts (TM_from_str "1RB0RD_1LC1LF_1LE1LD_1RA0LE_1RA0LC_0RG1RF_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RF_1RE1RD_1LA0RE_1LA0RC_0LG1LF_1RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F C E (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5647_02 : ~halts (TM_from_str "1RB0RD_1LC1LF_1RD0LB_1RB0RE_1RF1LA_0RC0RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5647_03 : ~halts (TM_from_str "1RB0RD_1LC1LF_1RD0LD_0RE0LD_1LA1RG_---0LC_0RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_5647_04 : ~halts (TM_from_str "1RB0RD_1LC1LF_1RE0LD_1RE1LG_0LF0RA_---1RA_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_5647_05 : ~halts (TM_from_str "1RB0RD_1LC1LF_1RE0LD_1RE1LG_1RB0RA_---1RA_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_5647_06 : ~halts (TM_from_str "1RB0RD_1LC1LF_1RE0LD_1RE1LG_1RB0RE_---1RA_0RG0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=11 *)
Lemma sbc7_5647_07 : ~halts (TM_from_str "1RB0RD_1LC1LG_0LG0LD_0RD0LE_0RF---_1RA1LC_1LF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RG_0RG0RD_0LD0RE_0LF---_1LA1RC_1RF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_5647_08 : ~halts (TM_from_str "1RB0RD_1LC1LG_0RA0LD_1LE0LE_1RC1LF_0LC1LB_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RG_0LA0RD_1RE0RE_1LC1RF_0RC1RB_---0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100101 d1=101101 d1a=- *)
Lemma sbc7_5647_09 : ~halts (TM_from_str "1RB0RD_1LC1LG_1LE1LD_1RA0RE_0LF0LC_0RD0LB_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1RG_1RE1RD_1LA0LE_0RF0RC_0LD0RB_---1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D C E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=0101 *)
Lemma sbc7_5647_10 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RA0LB_1RE---_1LB0RF_1RG1RF_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=0101 *)
Lemma sbc7_5647_11 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RA0LB_1RE---_1LE0RF_1RG1RF_0RC1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_5647_12 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RA0LB_1RE---_1RG0RF_0RG---_0RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_5647_13 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RA0LB_1RE0LA_1RG1RF_0RG---_0RC0RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=0101 d1a=01 *)
Lemma sbc7_5647_14 : ~halts (TM_from_str "1RB0RD_1LC1LG_1RA0LB_1RE0LE_0RC0RF_1RD---_0LG1RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
