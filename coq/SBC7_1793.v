(* SBC7_1793.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 1793) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_1793_00 : ~halts (TM_from_str "1RB0LC_0LA1RF_1LD0LE_1RA0RF_1LA1RE_1RG---_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_1793_01 : ~halts (TM_from_str "1RB0LC_0LA1RF_1LD1LE_0RC0LB_1LA---_1LA0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LF_1RD1RE_0LC0RB_1RA---_1RA0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [0;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_1793_02 : ~halts (TM_from_str "1RB0LC_0LA1RF_1LD1LE_0RC0LB_1LA---_1LG0RF_0RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LF_1RD1RE_0LC0RB_1RA---_1RG0LF_0LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_1793_03 : ~halts (TM_from_str "1RB0LC_0LA1RF_1LD1LE_0RC0LB_1LA0RG_---1RG_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0RA1LF_1RD1RE_0LC0RB_1RA0LG_---1LG_1LE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_1793_04 : ~halts (TM_from_str "1RB0LC_0LA1RF_1RD1LB_1RE0LA_0RB1LC_0RG0LB_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_1793_05 : ~halts (TM_from_str "1RB0LC_0LA1RF_1RD1LB_1RE0LA_0RB1LC_0RG0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_1793_06 : ~halts (TM_from_str "1RB0LC_0LA1RF_1RD1LB_1RE0LA_0RB1LC_1LB0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_1793_07 : ~halts (TM_from_str "1RB0LC_0LA1RF_1RD1LB_1RE0LD_0RB1LC_1RG0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_1793_08 : ~halts (TM_from_str "1RB0LC_0LA1RF_1RD1LB_1RE0LE_0RB1LC_0RG0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A E G (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;0;0;1;1;0] [1;1;0;1;1;0] [0;1;0;0;1;0] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_1793_09 : ~halts (TM_from_str "1RB0LC_0LA1RF_1RD1LB_1RE0LE_0RB1LC_1LB0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B B D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_1793_10 : ~halts (TM_from_str "1RB0LC_0LA1RF_1RD1LC_1RA1LE_0RB0LA_0RG0RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_1793_11 : ~halts (TM_from_str "1RB0LC_0LA1RF_1RD1LC_1RE1LA_1RA1RF_0RE0RG_---0RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C F B (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=1010 d1=1111 d1a=1111 *)
Lemma sbc7_1793_12 : ~halts (TM_from_str "1RB0LC_0LA1RF_1RD1LE_1RA1RF_0LA1LE_0RG0RD_0RA---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;1;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_1793_13 : ~halts (TM_from_str "1RB0LC_0LA1RG_1RD0RG_0RE---_0RF0RD_1LB1RC_0LF0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_1793_14 : ~halts (TM_from_str "1RB0LC_0LA1RG_1RD1LA_1LE1RF_1RD1LE_1RA0RD_1LC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
