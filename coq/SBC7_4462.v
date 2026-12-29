(* SBC7_4462.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4462) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_4462_00 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RB0LD_1LB0LF_0RA1RA_1RB0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1LB0RD_1RB0RF_0LA1LA_1LB0RB_0RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_4462_01 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RB0LD_1LB0LF_0RA1RA_1RB0LB_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1LB0RD_1RB0RF_0LA1LA_1LB0RB_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_4462_02 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RB0LD_1LB0LG_0RA1RF_1RB---_0LE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1LB0RD_1RB0RG_0LA1LF_1LB---_0RE0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_4462_03 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RB0LD_1LB0LG_0RA1RF_1RB---_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1LB0RD_1RB0RG_0LA1LF_1LB---_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001011 d1=101011 d1a=1 *)
Lemma sbc7_4462_04 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RB1LD_1RB0LF_1LB0RF_1LG0RC_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1LB1RD_1LB0RF_1RB0LF_1RG0LC_0RA---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4462_05 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RC0LD_0RB1LA_1RF---_1LA0RD_0RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4462_06 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RC0LD_0RB1LA_1RF---_1LA0RD_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4462_07 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RC0LD_0RB1LA_1RF---_1LC0RD_0RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4462_08 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RC0LD_0RB1LA_1RF---_1LC0RD_0RF1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4462_09 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RC0LD_0RB1LA_1RF---_1LC0RD_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=001 *)
Lemma sbc7_4462_10 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RC0LD_1LC1LE_1RF0LB_0RD0RG_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4462_11 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RC0LD_1RA1LA_1RF---_1RD0RG_0RB1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4462_12 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RD0LC_1LB0LF_1RA0LB_0RA1RF_---0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_4462_13 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RD0LC_1LB0RF_1RA0LB_1RB---_0RF0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_4462_14 : ~halts (TM_from_str "1RB0LG_1LC0RE_1RD1RC_1LE---_1RB1LF_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LE_1LD1LC_1RE---_1LB1RF_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.
