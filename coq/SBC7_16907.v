(* SBC7_16907.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16907) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_16907_00 : ~halts (TM_from_str "1RB1RD_1RC1RE_1RD1RG_1LE1RE_0RC0LF_1LB0LA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_16907_01 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LA1RF_0LE0RC_1LB1LD_0RD0RG_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16907_02 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LD0LE_0RF1LC_0RA---_0LG0RE_1RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_16907_03 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LD0LF_1RE0RC_1LC0RA_1RA0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B E [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=101111 d1=101011 d1a=1 *)
Lemma sbc7_16907_04 : ~halts (TM_from_str "1RB1RD_1RC1RF_0LD0RD_1RA1LE_0LG0RB_1LG---_1LD0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D D A [0] [1] [0;1;0] [1] [1;0;1;1;1;1] [1;0;1;0;1;1] [0;1;0;0;1;0] [1] [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16907_05 : ~halts (TM_from_str "1RB1RD_1RC1RF_1LA0RG_0LE1LD_0RF0LC_0LC0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LF_1RA0LG_0RE1RD_0LF0RC_0RC0RE_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E A [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16907_06 : ~halts (TM_from_str "1RB1RD_1RC1RF_1LA0RG_0LE1LD_1LA0LC_0LC0LE_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LF_1RA0LG_0RE1RD_1RA0RC_0RC0RE_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E A [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_16907_07 : ~halts (TM_from_str "1RB1RD_1RC1RF_1LD0RD_0RF0LE_0LC0LE_1RA1RG_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C F D [0] [0] [0] [0] [1;1;0] [0;1;0] [0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16907_08 : ~halts (TM_from_str "1RB1RD_1RC1RG_0LD0RB_0LF0RE_1LC---_1RA0RE_0RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_16907_09 : ~halts (TM_from_str "1RB1RD_1RC1RG_0LD1RA_1LF0RE_1LC0RB_1LB0RA_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D C D [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16907_10 : ~halts (TM_from_str "1RB1RD_1RC1RG_0RD0RB_1RE0LE_1LA1RF_1LD---_1RC0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E C G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_16907_11 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LA0RD_0RF1LE_0LA0LD_0LA0LC_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C F [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16907_12 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LA0RF_0LE1LD_1LB0LC_1RA---_0LC0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LG_1RA0LF_0RE1RD_1RB0RC_1LA---_0RC0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E A [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16907_13 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LA0RF_0LE1LD_1LB0LC_1RA---_0LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LG_1RA0LF_0RE1RD_1RB0RC_1LA---_0RC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E A [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_16907_14 : ~halts (TM_from_str "1RB1RD_1RC1RG_1LA0RF_0LE1LD_1LB0LC_1RA---_1RD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1LC1LG_1RA0LF_0RE1RD_1RB0RC_1LA---_1LD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E A [1] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.
