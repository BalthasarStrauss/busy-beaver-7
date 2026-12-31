(* SBC7_16628.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16628) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16628_00 : ~halts (TM_from_str "1RB1RB_0RC0RD_0LD---_1LE0RA_1RG0LF_0LE1RD_1RA0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=001111 d1=001001 d1a=- *)
Lemma sbc7_16628_01 : ~halts (TM_from_str "1RB1RB_0RC0RD_1LD0RG_1LE0RE_1RA1LF_0RF0LC_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A B [1] [1] [1;1;0] [1] [0;0;1;1;1;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16628_02 : ~halts (TM_from_str "1RB1RB_0RC0RD_1LD1RE_0LE---_1RG0LF_0RC0LB_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_16628_03 : ~halts (TM_from_str "1RB1RB_0RC0RD_1LD1RE_0LE---_1RG0LF_0RC0LB_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E C G [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_16628_04 : ~halts (TM_from_str "1RB1RB_0RC0RE_0LD1LC_1LE1LA_0RA0LF_1LG---_1LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LE_0RD1RC_1RE1RA_0LA0RF_1RG---_1RC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D G [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_16628_05 : ~halts (TM_from_str "1RB1RB_0RC0RE_0LD1LC_1LE1LA_0RA0LF_1LG---_1RC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LE_0RD1RC_1RE1RA_0LA0RF_1RG---_1LC1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D G [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=111010 d1=110010 d1a=- *)
Lemma sbc7_16628_06 : ~halts (TM_from_str "1RB1RB_0RC0RE_0LD1LC_1LE1LA_0RA0LF_1LG---_1RG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LE_0RD1RC_1RE1RA_0LA0RF_1RG---_1LG1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A D G [0] [0] [0;1;0] [0] [1;1;1;0;1;0] [1;1;0;0;1;0] [0;1;0;0;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16628_07 : ~halts (TM_from_str "1RB1RB_0RC0RE_0RD0LC_0LE0RG_1LF0LA_1RD1LB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16628_08 : ~halts (TM_from_str "1RB1RB_0RC0RE_0RD0LE_0LE0RG_1LF0LA_1RD1LB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16628_09 : ~halts (TM_from_str "1RB1RB_0RC0RE_0RD0LE_1LB0RG_1LF0LA_1RD1LB_1RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E D [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16628_10 : ~halts (TM_from_str "1RB1RB_0RC0RE_0RD0RB_0LE1RA_1LD0LF_0RG0LG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16628_11 : ~halts (TM_from_str "1RB1RB_0RC0RE_0RD0RB_0LE1RA_1LD0LF_1RB0LG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16628_12 : ~halts (TM_from_str "1RB1RB_0RC0RE_0RD0RB_0LE1RA_1LD0LF_1RG0LG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_16628_13 : ~halts (TM_from_str "1RB1RB_0RC0RE_0RD0RB_0LE1RF_1LD0LF_1RB0LG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_16628_14 : ~halts (TM_from_str "1RB1RB_0RC0RE_1LD1RF_0LE0LG_0RF1LC_0LA0LB_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_0LC0LE_1RD1LF_0RE0RG_0LF1RC_0RA0RB_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
