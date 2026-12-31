(* SBC7_9995.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9995) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9995_00 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RA1LA_---0RE_1LF1RG_0LA1LC_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9995_01 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RA1LA_---0RE_1LF1RG_0LA1LF_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0100 d1=1100 d1a=1 *)
Lemma sbc7_9995_02 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RA1LA_---0RE_1LF1RG_0LA1RC_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;0] [1;1;0;0] [1;1;1;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=0001 d1=0011 d1a=001 *)
Lemma sbc7_9995_03 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RA1LA_---0RE_1RF1RG_0LA1RC_0RE0RB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F E D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;1] [0;0;1;1] [1;1;1;1] [0;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_9995_04 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RB0RD_1RE1LA_0LA1RC_0LE0LG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9995_05 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RB1RB_1LE0RE_0LA0RB_0LG---_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_0LB1LB_1RE0LE_0RA0LB_0RG---_1RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_9995_06 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RB1RB_1RE0LA_0LA1RC_0LE0LG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=100101 d1=101101 d1a=101 *)
Lemma sbc7_9995_07 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RB1RB_1RE0LA_0LA1RC_0LE0LG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E D (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;0;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_9995_08 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RB1RB_1RE1LA_0LA1RC_0LE0LG_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110010 d1=110110 d1a=1101 *)
Lemma sbc7_9995_09 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RB1RB_1RE1LA_0LA1RC_0LE0LG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A C D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;1;0;0;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1;0;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9995_10 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RC1RB_1LE0RE_0LA0LC_0LG---_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_0LC1LB_1RE0LE_0RA0RC_0RG---_1RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9995_11 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RC1RB_1LE0RE_0LA0RC_0LG---_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_0LC1LB_1RE0LE_0RA0LC_0RG---_1RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9995_12 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RD1RB_1LE0RE_0LA0RC_0LG---_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1RC0LD_0LD1LB_1RE0LE_0RA0LC_0RG---_1RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_9995_13 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RE0LD_1RA0LE_1LC1RB_---0LG_1RG0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_9995_14 : ~halts (TM_from_str "1RB1LF_1LC0RD_0RE0LD_1RA0LE_1LC1RE_---0LG_1RG0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.
