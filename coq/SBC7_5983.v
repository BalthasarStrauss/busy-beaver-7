(* SBC7_5983.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5983) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5983_00 : ~halts (TM_from_str "1RB0RE_1LC1LA_1RF0LD_1LA0LG_1LC0LB_1RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5983_01 : ~halts (TM_from_str "1RB0RE_1LC1LA_1RF0LD_1LA0LG_1LC0LE_1RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5983_02 : ~halts (TM_from_str "1RB0RE_1LC1LA_1RF0LD_1LA0LG_1RD0LB_1RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5983_03 : ~halts (TM_from_str "1RB0RE_1LC1LA_1RF0LD_1LA1RA_1LC0LB_1RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5983_04 : ~halts (TM_from_str "1RB0RE_1LC1LA_1RF0LD_1LA1RA_1LC0LE_1RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_5983_05 : ~halts (TM_from_str "1RB0RE_1LC1LA_1RF1LD_1LA1LF_1RB1RE_0LC0LG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RA_1LF1RD_1RA1RF_1LB1LE_0RC0RG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5983_06 : ~halts (TM_from_str "1RB0RE_1LC1LA_1RF1LD_1RE0LG_1LC0LB_1RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_5983_07 : ~halts (TM_from_str "1RB0RE_1LC1LA_1RF1LD_1RE1RA_1LC0LB_1RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_5983_08 : ~halts (TM_from_str "1RB0RE_1LC1LB_1LD1LC_1RA0LC_1RF1RD_---0RG_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_5983_09 : ~halts (TM_from_str "1RB0RE_1LC1LB_1LF0LD_1RD1LA_---0RF_1RA1RG_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RB_1RF0RD_1LD1RA_---0LF_1LA1LG_1LD0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F B A (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0;1] [1;0;0;1] [0;0;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_5983_10 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB0LF_1RF1RA_1LC0LG_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB0RF_1LF1LA_1RC0RG_---0LC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_5983_11 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB0LF_1RF1RA_1LC1LG_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB0RF_1LF1LA_1RC1RG_---0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_5983_12 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB0LG_0RF1LE_0LA1RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB0RG_0LF1RE_0RA1LA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_5983_13 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB0LG_0RF1LE_0LA1RA_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB0RG_0LF1RE_0RA1LA_1LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_5983_14 : ~halts (TM_from_str "1RB0RE_1LC1LB_1RA1LD_0LB0LG_0RF1LE_1LA1RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_1RC1RB_1LA1RD_0RB0RG_0LF1RE_1RA1LA_0LE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1] 15000%N. Qed.
