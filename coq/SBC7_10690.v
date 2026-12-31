(* SBC7_10690.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10690) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10690_00 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LA1LD_1LE---_1RF0LB_0LF0RB_1RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_0RA1RD_1RE---_1LF0RB_0RF0LB_1LF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10690_01 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LA1LD_1LE---_1RF0LB_0LG0RB_1RF1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_0RA1RD_1RE---_1LF0RB_0RG0LB_1LF1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10690_02 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LA1LD_1LE---_1RF0LB_0LG0RB_1RF1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_0RA1RD_1RE---_1LF0RB_0RG0LB_1LF1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B D B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=10 d1=11 d1a=11 *)
Lemma sbc7_10690_03 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LB0LD_1RE0LC_1RF---_1RA1LF_0RD1RB") c0.
Proof. solve_sbc7_vm 5000%N 6%nat F B G (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10690_04 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LC0LD_0LE0LE_1LF---_1LA1LC_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_0RC0RD_0RE0RE_1RF---_1RA1RC_0LA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_10690_05 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LC0LD_0LE0RA_1LF---_1LA1LC_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_0RC0RD_0RE0LA_1RF---_1RA1RC_0LA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A D C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10690_06 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LC1LD_0LE0LE_1LF---_1LA1LC_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_0RC1RD_0RE0RE_1RF---_1RA1RC_0LA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10690_07 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LC1LD_0LE0RA_1LF---_1LA1LC_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_0RC1RD_0RE0LA_1RF---_1RA1RC_0LA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10690_08 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LC1LD_0LE0RC_1LF---_1LA1LC_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_0RC1RD_0RE0LC_1RF---_1RA1RC_0LA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_10690_09 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LC1LD_1RC0LE_1LF---_1LA1LC_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_0RC1RD_1LC0RE_1RF---_1RA1RC_0LA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=110 d1=100 d1a=- *)
Lemma sbc7_10690_10 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LD0LC_1LE0LB_0RF0RD_1RA1RG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;0] [1;0;0] [0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_10690_11 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LD1RC_0RA1RE_1LF0LF_1LB1LE_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_0RD1LC_0LA1LE_1RF0RF_1RB1RE_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat C E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10690_12 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LE0LD_0LE---_0RF0LB_1LE1LA_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LG_0RE0RD_0RE---_0LF0RB_1RE1RA_1LF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10690_13 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LF0RD_1RA0RE_1RC0LC_1LE1RF_0LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10690_14 : ~halts (TM_from_str "1RB1RB_1LC0RG_0LF0RD_1RA0RE_1RC0LC_1LE1RF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
