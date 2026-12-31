(* SBC7_12778.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12778) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12778_00 : ~halts (TM_from_str "1RB---_0RC1RA_1LD1RG_0LE0RF_1RB0LF_0RC0LB_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12778_01 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LG_0LF0RA_1RA0RD_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RG_0RF0LA_1LA0LD_1RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12778_02 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_0LE0LG_1LF0RA_1LA0RD_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_0RE0RG_1RF0LA_1RA0LD_1RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12778_03 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_1LE0LF_0LA0RB_1LD1LG_0RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_1RE0RF_0RA0LB_1RD1RG_0LC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12778_04 : ~halts (TM_from_str "1RB---_0RC1RB_1LC1LD_1LE0LF_0LA0RB_1LD1LG_1RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RC1RD_1RE0RF_0RA0LB_1RD1RG_1LC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12778_05 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1LF_1LE0LC_0LA1LF_0LG0LD_1LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1RF_1RE0RC_0RA1RF_0RG0RD_1RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12778_06 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1LF_1LE0LC_0RB1LF_0LG0LD_1LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1RF_1RE0RC_0LB1RF_0RG0RD_1RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12778_07 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1LF_1LE0LC_0RG1LF_0LG0LD_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LB_1RD1RF_1RE0RC_0LG1RF_0RG0RD_1RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1000 d1a=- *)
Lemma sbc7_12778_08 : ~halts (TM_from_str "1RB---_0RC1RB_1LD1RE_0LE0RG_1LB1LF_0LC0RD_0LF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;0;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_12778_09 : ~halts (TM_from_str "1RB---_0RC1RD_0LD0RF_0LE0RG_1RF1LC_0RA0RD_1LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LD_0RD0LF_0RE0LG_1LF1RC_0LA0LD_1RC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [1;1;0;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_12778_10 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0LA_1LB0LE_0LG0LF_1LE1RC_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LE_1RD0RA_1RB0RE_0RG0RF_1RE1LC_1RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12778_11 : ~halts (TM_from_str "1RB---_0RC1RE_1LD0RF_1RE1RF_1RA0LD_0RG0LF_1LC1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=00111 d1=11111 d1a=11 *)
Lemma sbc7_12778_12 : ~halts (TM_from_str "1RB---_0RC1RE_1LD1RF_1RB0LE_0LD1RC_0RA0RG_0LE0RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E F [0] [1] [1;1;1] [1] [0;0;1;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=110 d1=010 d1a=- *)
Lemma sbc7_12778_13 : ~halts (TM_from_str "1RB---_0RC1RG_0LD0RG_1LE0LD_1LF1LC_0LA0RE_1RB1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC1LG_0RD0LG_1RE0RD_1RF1RC_0RA0LE_1LB1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0] [0] [1;1;0] [0;1;0] [0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011 d1=111 d1a=1 *)
Lemma sbc7_12778_14 : ~halts (TM_from_str "1RB---_0RC1RG_1LB0LD_1LE1RB_0LG0LF_0RD1LC_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B G [0] [1] [1;1] [1] [0;1;1] [1;1;1] [1;1;1] [1] [1;1] 15000%N. Qed.
