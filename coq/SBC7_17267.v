(* SBC7_17267.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17267) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_17267_00 : ~halts (TM_from_str "1RB1RG_0RC0RA_0LD1RF_1LE0LB_0LA1LE_0LB1RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LA_0RD1LF_1RE0RB_0RA1RE_0RB1LD_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_17267_01 : ~halts (TM_from_str "1RB1RG_0RC0RA_0LD1RF_1LE0LB_0LA1LE_1LF1RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LA_0RD1LF_1RE0RB_0RA1RE_1RF1LD_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0111 d1a=- *)
Lemma sbc7_17267_02 : ~halts (TM_from_str "1RB1RG_0RC0RA_0LD1RF_1LE0LB_0LA1LE_1RC1RD_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC0LA_0RD1LF_1RE0RB_0RA1RE_1LC1LD_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B E [1] [0] [0;1] [0] [0;1;1;0] [0;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17267_03 : ~halts (TM_from_str "1RB1RG_0RC0RA_0LD1RF_1LE1RD_1RC0LD_1RB---_0LD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17267_04 : ~halts (TM_from_str "1RB1RG_0RC0RA_0LD1RF_1LE1RD_1RC0LD_1RB---_1LE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17267_05 : ~halts (TM_from_str "1RB1RG_0RC0RA_0LD1RF_1LE1RD_1RC0LD_1RB---_1LG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17267_06 : ~halts (TM_from_str "1RB1RG_0RC0RA_0LD1RF_1LE1RG_1RC0LD_1RB---_1LE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17267_07 : ~halts (TM_from_str "1RB1RG_0RC0RA_0LD1RF_1RC0LE_1LD1RE_1RB---_0LE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17267_08 : ~halts (TM_from_str "1RB1RG_0RC0RA_0LD1RF_1RC0LE_1LD1RE_1RB---_1LD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17267_09 : ~halts (TM_from_str "1RB1RG_0RC0RA_0LD1RF_1RC0LE_1LD1RE_1RB---_1LG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17267_10 : ~halts (TM_from_str "1RB1RG_0RC0RA_0RD0LB_0LE1RA_1RD0LF_1LE1RF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17267_11 : ~halts (TM_from_str "1RB1RG_0RC0RA_0RD0LC_0LE1RA_1RD0LF_1LE1RF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17267_12 : ~halts (TM_from_str "1RB1RG_0RC0RA_0RD0LD_0LE1RA_1RD0LF_1LE1RF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17267_13 : ~halts (TM_from_str "1RB1RG_0RC0RA_0RD0LE_0LE1RA_1RD0LF_1LE1RF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17267_14 : ~halts (TM_from_str "1RB1RG_0RC0RA_0RD0LF_0LE1RA_1RD0LF_1LE1RF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.
