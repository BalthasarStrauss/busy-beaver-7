(* SBC7_15368.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15368) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15368_00 : ~halts (TM_from_str "1RB1LB_1RC0LF_0RD---_1LE1RF_1RA1RB_0RG1LE_0LB0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15368_01 : ~halts (TM_from_str "1RB1LB_1RC0LF_1LD0RA_1LB1LE_---1LD_0LC0LG_1LA0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RF_1RD0LA_1RB1RE_---1RD_0RC0RG_1RA0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A B A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15368_02 : ~halts (TM_from_str "1RB1LB_1RC0LF_1LD0RA_1LB1LE_---1LD_0LC0LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RF_1RD0LA_1RB1RE_---1RD_0RC0RG_1RB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_15368_03 : ~halts (TM_from_str "1RB1LB_1RC0LF_1LD0RA_1LF0LE_---1RD_1RG0LG_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RF_1RD0LA_1RF0RE_---1LD_1LG0RG_1RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D F [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_15368_04 : ~halts (TM_from_str "1RB1LB_1RC0LF_1LD0RA_1LF1LE_---0RB_1RG0LG_1LF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RF_1RD0LA_1RF1RE_---0LB_1LG0RG_1RF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D F [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=1111 d1a=101 *)
Lemma sbc7_15368_05 : ~halts (TM_from_str "1RB1LB_1RC0LF_1LD1LC_1RG0LE_1LC1LA_---0RD_1LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RF_1RD1RC_1LG0RE_1RC1RA_---0LD_1RG1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [1] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1;0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15368_06 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD---_1LE1RE_0RG0LF_0LA1RF_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15368_07 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD0RC_1LE0RE_1LB1RF_0LA1LG_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15368_08 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD0RC_1LE0RG_---1RA_0LA1LE_1LB1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15368_09 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD0RG_1LE1RE_0RC0LF_0LA1LB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15368_10 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD0RG_1LE1RE_0RC0LF_0LA1LB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15368_11 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD0RG_1LE1RE_0RC0LF_0LA1LE_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_15368_12 : ~halts (TM_from_str "1RB1LB_1RC0LF_1RD0RG_1LE1RE_0RC0LF_0LA1RF_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_15368_13 : ~halts (TM_from_str "1RB1LB_1RC0LG_1LD0RA_1LA1LE_---1LF_1LB0LA_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RG_1RD0LA_1RA1RE_---1RF_1RB0RA_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_15368_14 : ~halts (TM_from_str "1RB1LB_1RC0LG_1LD0RA_1LG0LE_---1RF_1LG0LC_1RF0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_1LC0RG_1RD0LA_1RG0RE_---1LF_1RG0RC_1LF0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D G [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.
