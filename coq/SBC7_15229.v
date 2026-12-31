(* SBC7_15229.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15229) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15229_00 : ~halts (TM_from_str "1RB0RG_1RC0RA_0RD0LF_0LD1LE_---1LF_0LG1RD_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15229_01 : ~halts (TM_from_str "1RB0RG_1RC0RA_0RD1LB_1LE1RF_0LF---_1RC0LG_0RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15229_02 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0LE_1LB0RD_0LF1LE_1RF1RB_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_15229_03 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0LF_1RC0LE_0LF1RB_1LC1LA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0RF_1LC0RE_0RF1LB_1RC1RA_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C F [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_15229_04 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0LF_1RC0LE_0LF1RB_1LC1LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0RF_1LC0RE_0RF1LB_1RC1RA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C F [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_15229_05 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0LF_1RC0LE_0LF1RD_1LC1LA_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0RF_1LC0RE_0RF1LD_1RC1RA_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C F [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=010011 d1=001011 d1a=001 *)
Lemma sbc7_15229_06 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0LF_1RC0LE_0LF1RD_1LC1LA_---0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0RF_1LC0RE_0RF1LD_1RC1RA_---0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C F [1] [1] [0;1;0] [1] [0;1;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_15229_07 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0LG_0LB0LE_1LA0LF_1LA---_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0RG_0RB0RE_1RA0RF_1RA---_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1001 d1=1010 d1a=- *)
Lemma sbc7_15229_08 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0LG_0LB0LE_1LA1LF_0RD---_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0RG_0RB0RE_1RA1RF_0LD---_0RC1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [1;0;0;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_15229_09 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD0LG_0LF1LE_1LC0LD_0RA---_0RF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0LA_1RD0RG_0RF1RE_1RC0RD_0LA---_0LF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001111 d1=010111 d1a=- *)
Lemma sbc7_15229_10 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD1LE_0LA0LC_0RF1RE_1LA0LC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B F [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;1;0;1;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001111 d1=010111 d1a=- *)
Lemma sbc7_15229_11 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD1LE_0LA0LC_0RF1RE_1LG0LC_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E B F [1] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;1;0;1;1;1] [0;1;0;0;1;0] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_15229_12 : ~halts (TM_from_str "1RB0RG_1RC0RA_1LD1RF_1RA0LE_0LD1RC_1LC0RB_---1LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [1;1] [1] [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101100 d1=111100 d1a=11 *)
Lemma sbc7_15229_13 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD0LA_0LE0RF_1RA1LF_0LD1LC_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C B [0] [1] [1;0;0] [1] [1;0;1;1;0;0] [1;1;1;1;0;0] [1;0;0;1;0;0] [1;1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_15229_14 : ~halts (TM_from_str "1RB0RG_1RC0RA_1RD0LD_0LC1LE_0LF1LE_1RF1RB_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E B G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
