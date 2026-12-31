(* SBC7_9534.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 9534) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9534_00 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LD0RD_1LE0RB_0LF0LG_1LA1RB_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_1RD0LD_1RE0LB_0RF0RG_1RA1LB_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9534_01 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LE1RD_0LA0RB_1LD1LF_0LA0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_1RE1LD_0RA0LB_1RD1RF_0RA0RG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9534_02 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LE1RD_0LA0RB_1LD1LF_0LC0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_1RE1LD_0RA0LB_1RD1RF_0RC0RG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=100 d1=111 d1a=111 *)
Lemma sbc7_9534_03 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LE1RD_0RE0RB_1LD1LF_0LA0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_1RE1LD_0LE0LB_1RD1RF_0RA0RG_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=01 d1=11 d1a=1 *)
Lemma sbc7_9534_04 : ~halts (TM_from_str "1RB1LE_1LC1RB_1LG1LD_0RA0LC_1RF0RE_1LD1RA_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_1RG1RD_0LA0RC_1LF0LE_1RD1LA_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_9534_05 : ~halts (TM_from_str "1RB1LE_1LC1RB_1RD0LD_0LB0RE_1RF0LF_0RA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_9534_06 : ~halts (TM_from_str "1RB1LE_1LC1RB_1RD0LD_0LB0RE_1RF1LA_0RA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_9534_07 : ~halts (TM_from_str "1RB1LE_1LC1RB_1RD0LD_0LB0RE_1RF1RB_0RA0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_9534_08 : ~halts (TM_from_str "1RB1LE_1LC1RB_1RD1RD_0LF0RE_1LF0RB_0LA0RG_---0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LB_1LD1LD_0RF0LE_1RF0LB_0RA0LG_---0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_9534_09 : ~halts (TM_from_str "1RB1LE_1LC1RC_0LE0LD_1LB1LC_1RA1RF_0RA0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C B A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_9534_10 : ~halts (TM_from_str "1RB1LE_1LC1RC_0RE1LD_1RA1LF_1RB0LC_0LE0LG_1RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_1RC1LC_0LE1RD_1LA1RF_1LB0RC_0RE0RG_1LC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_9534_11 : ~halts (TM_from_str "1RB1LE_1LC1RC_1RD0LB_0LF0LA_1RE0LB_1RB0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F D (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_9534_12 : ~halts (TM_from_str "1RB1LE_1LC1RC_1RD0LB_0LF0LA_1RF0LB_1RB0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F B (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_9534_13 : ~halts (TM_from_str "1RB1LE_1LC1RD_---0RB_0RE1RG_0LF0RA_1LG1LC_1RE1LE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;1;0;1;1] [0;1;1;0;1;1] [0;1;1;0;1;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_9534_14 : ~halts (TM_from_str "1RB1LE_1LC1RD_0LD0LD_0RE0LA_0LF0RG_1RG1RC_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
