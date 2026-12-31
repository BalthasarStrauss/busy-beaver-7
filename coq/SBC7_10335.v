(* SBC7_10335.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10335) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_10335_00 : ~halts (TM_from_str "1RB1LG_1LC0LD_1LG1LD_1LE0RE_1RF1LF_0LB0RA_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RD_1RG1RD_1RE0LE_1LF1RF_0RB0LA_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10335_01 : ~halts (TM_from_str "1RB1LG_1LC0LD_1RC1RB_0LA1RE_0RF---_1LD0RD_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RD_1LC1LB_0RA1LE_0LF---_1RD0LD_0RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10335_02 : ~halts (TM_from_str "1RB1LG_1LC0LD_1RC1RB_0LA1RE_0RF---_1LD0RD_0LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RD_1LC1LB_0RA1LE_0LF---_1RD0LD_0RB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10335_03 : ~halts (TM_from_str "1RB1LG_1LC0LD_1RC1RB_0LA1RE_0RF---_1LD0RD_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RD_1LC1LB_0RA1LE_0LF---_1RD0LD_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10335_04 : ~halts (TM_from_str "1RB1LG_1LC0LD_1RD0LB_0LA0RE_1RF1RD_0RD0RF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10335_05 : ~halts (TM_from_str "1RB1LG_1LC0LD_1RD1RB_0LA1RE_0RF---_1LD0RD_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RD_1LD1LB_0RA1LE_0LF---_1RD0LD_0RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10335_06 : ~halts (TM_from_str "1RB1LG_1LC0LD_1RD1RB_0LA1RE_0RF---_1LD0RD_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RD_1LD1LB_0RA1LE_0LF---_1RD0LD_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10335_07 : ~halts (TM_from_str "1RB1LG_1LC0LD_1RD1RB_0LA1RE_0RF---_1LD0RD_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RD_1LD1LB_0RA1LE_0LF---_1RD0LD_0RB1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10335_08 : ~halts (TM_from_str "1RB1LG_1LC0LD_1RE1LA_0LC1LB_0LF0RE_0RC1RB_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RD_1LE1RA_0RC1RB_0RF0LE_0LC1LB_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10335_09 : ~halts (TM_from_str "1RB1LG_1LC0LD_1RE1LA_0LC1LB_1LC0RF_1RE0RC_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RD_1LE1RA_0RC1RB_1RC0LF_1LE0LC_0LF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10335_10 : ~halts (TM_from_str "1RB1LG_1LC0LD_1RE1LA_0LC1LB_1LC0RF_1RE0RF_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RD_1LE1RA_0RC1RB_1RC0LF_1LE0LF_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10335_11 : ~halts (TM_from_str "1RB1LG_1LC0LD_1RF1RB_0LA1RE_0RF---_1LD0RD_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RD_1LF1LB_0RA1LE_0LF---_1RD0LD_0RB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10335_12 : ~halts (TM_from_str "1RB1LG_1LC0LD_1RF1RB_0LA1RE_0RF---_1LD0RD_0LB1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RD_1LF1LB_0RA1LE_0LF---_1RD0LD_0RB1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10335_13 : ~halts (TM_from_str "1RB1LG_1LC0LE_---0LD_1RA1RE_0LF0RD_1RD1LD_---0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RE_---0RD_1LA1LE_0RF0LD_1LD1RD_---0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_10335_14 : ~halts (TM_from_str "1RB1LG_1LC0LE_---0LD_1RA1RE_0LF0RD_1RG1LD_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0RE_---0RD_1LA1LE_0RF0LD_1LG1RD_1LA0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.
