(* SBC7_14719.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14719) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=1001 d1=1111 d1a=1111 *)
Lemma sbc7_14719_00 : ~halts (TM_from_str "1RB0RD_0LC0RA_0LE0RD_1LB1RG_0LF1RB_1RE1RF_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_14719_01 : ~halts (TM_from_str "1RB0RD_0LC0RA_0LE0RD_1LB1RG_0LF1RB_1RF0RA_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A B [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=1000 d1=1111 d1a=1111 *)
Lemma sbc7_14719_02 : ~halts (TM_from_str "1RB0RD_0LC0RA_0LE0RD_1LB1RG_0LF1RB_1RF0RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A B [0] [0] [1] [0] [1;0;0;0] [1;1;1;1] [1;1;1;1] [1;1;1;1] [1;0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14719_03 : ~halts (TM_from_str "1RB0RD_0LC0RA_0LE0RD_1LB1RG_1LF1RB_1RD---_1RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B G [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000111 d1=001111 d1a=001 *)
Lemma sbc7_14719_04 : ~halts (TM_from_str "1RB0RD_0LC0RA_0LE1RD_1LB1RE_1RA0LF_0LG1LB_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E A [0] [1] [0;0;1] [1] [0;0;0;1;1;1] [0;0;1;1;1;1] [0;0;1;0;0;1] [0;0;1] [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_14719_05 : ~halts (TM_from_str "1RB0RD_0LC0RA_0LE1RD_1LB1RE_1RF0LG_1RB---_0LA1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [1] [0;1;0] [1] [0;1;1;1;0;0] [1;1;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_14719_06 : ~halts (TM_from_str "1RB0RD_0LC0RA_0LE1RD_1LB1RE_1RF0LG_1RB---_0LF1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [1] [0;1;0] [1] [0;1;1;1;0;0] [1;1;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=011100 d1=111100 d1a=1 *)
Lemma sbc7_14719_07 : ~halts (TM_from_str "1RB0RD_0LC0RA_0LE1RD_1LB1RE_1RF0LG_1RB---_0RD1LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E B F [0] [1] [0;1;0] [1] [0;1;1;1;0;0] [1;1;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14719_08 : ~halts (TM_from_str "1RB0RD_0LC0RA_0LF0RD_1LE1RF_0LC0RG_1RF1RE_---1LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_14719_09 : ~halts (TM_from_str "1RB0RD_0LC0RA_0LF0RD_1LE1RF_0LC1RG_1RF1RE_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C F G [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14719_10 : ~halts (TM_from_str "1RB0RD_0LC0RA_0RF0LD_0LE---_1RC1LB_1LD0RG_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LA_0LF0RD_0RE---_1LC1RB_1RD0LG_0RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14719_11 : ~halts (TM_from_str "1RB0RD_0LC0RA_0RF0LD_0LE---_1RC1LB_1LD1RG_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LA_0LF0RD_0RE---_1LC1RB_1RD1LG_0RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=- *)
Lemma sbc7_14719_12 : ~halts (TM_from_str "1RB0RD_0LC0RA_0RF0LD_0LE---_1RC1LB_1LD1RG_0RA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LA_0LF0RD_0RE---_1LC1RB_1RD1LG_0LA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14719_13 : ~halts (TM_from_str "1RB0RD_0LC0RA_0RF0LD_0LE---_1RC1LB_1LG0RG_0LE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LA_0LF0RD_0RE---_1LC1RB_1RG0LG_0RE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14719_14 : ~halts (TM_from_str "1RB0RD_0LC0RA_0RF0LD_0LE---_1RC1LB_1LG0RG_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_0RC0LA_0LF0RD_0RE---_1LC1RB_1RG0LG_0RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
