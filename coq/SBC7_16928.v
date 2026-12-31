(* SBC7_16928.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16928) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_16928_00 : ~halts (TM_from_str "1RB1RE_0LC0RD_1LD1LB_1RE1LG_1LC0RF_0RA---_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LD_1RD1RB_1LE1RG_1RC0LF_0LA---_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [0] [0] [1;0;0] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16928_01 : ~halts (TM_from_str "1RB1RE_0LC0RD_1RD0LC_1LE1RF_1LC1RB_---0RG_1RA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [0] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16928_02 : ~halts (TM_from_str "1RB1RE_0LC0RE_0LD0RC_0RE0LG_1RF1LB_1LD0RE_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LE_0RD0LC_0LE0RG_1LF1RB_1RD0LE_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16928_03 : ~halts (TM_from_str "1RB1RE_0LC0RE_0RE0LD_1LA---_1RF1LG_1LC0RE_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LE_0LE0RD_1RA---_1LF1RG_1RC0LE_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16928_04 : ~halts (TM_from_str "1RB1RE_0LC0RE_0RE0LD_1LA---_1RF1LG_1LC0RE_0LF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LE_0LE0RD_1RA---_1LF1RG_1RC0LE_0RF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16928_05 : ~halts (TM_from_str "1RB1RE_0LC0RE_0RE0LD_1LA---_1RF1LG_1LC0RE_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LE_0LE0RD_1RA---_1LF1RG_1RC0LE_1LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16928_06 : ~halts (TM_from_str "1RB1RE_0LC0RE_0RE0LD_1LE---_1RF0LB_1LC1RG_1LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LE_0LE0RD_1RE---_1LF0RB_1RC1LG_1RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16928_07 : ~halts (TM_from_str "1RB1RE_0LC0RE_0RG0LD_1LA---_0RF1LG_1LC1LA_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LE_0LG0RD_1RA---_0LF1RG_1RC1RA_1LF0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16928_08 : ~halts (TM_from_str "1RB1RE_0LC0RE_1LA0RD_0RB0LC_1RC1LF_---1LG_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16928_09 : ~halts (TM_from_str "1RB1RE_0LC0RE_1LA0RD_0RB0LD_1RC1LF_---1LG_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C B [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16928_10 : ~halts (TM_from_str "1RB1RE_0LC0RE_1LA1RD_1LB0LD_1RF0RD_1RA0RG_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat C B F [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_16928_11 : ~halts (TM_from_str "1RB1RE_0LC0RE_1LD1RC_1RA1LB_0RF0LG_0LD1RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B B F [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_16928_12 : ~halts (TM_from_str "1RB1RE_0LC0RE_1RA0LD_1LC1RD_1RF0RG_0RC1LG_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D E B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16928_13 : ~halts (TM_from_str "1RB1RE_0LC0RE_1RE1RD_1LB1RF_0RD0LD_0RB1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16928_14 : ~halts (TM_from_str "1RB1RE_0LC0RE_1RG0LD_1LA---_1RF1LG_1LC0RE_0LB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC0LE_1LG0RD_1RA---_1LF1RG_1RC0LE_0RB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
