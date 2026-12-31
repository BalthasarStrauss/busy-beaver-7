(* SBC7_20375.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20375) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20375_00 : ~halts (TM_from_str "1RB1RG_0RC1LA_1LD0RD_0LE0LF_1RB1LC_0RE---_0LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1RA_1RD0LD_0RE0RF_1LB1RC_0LE---_0RE0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_20375_01 : ~halts (TM_from_str "1RB1RG_0RC1LA_1LD1LC_1LE0RA_1LF0LE_1LA0LB_---1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1RA_1RD1RC_1RE0LA_1RF0RE_1RA0RB_---1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E A [1] [0] [0;1;1] [0] [0;0;0;1;1;0] [1;1;0;1;1;0] [0;1;1;0;1;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20375_02 : ~halts (TM_from_str "1RB1RG_0RC1LB_1RD0LF_1RE0RA_1RF---_0LC1LA_0RE0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_20375_03 : ~halts (TM_from_str "1RB1RG_0RC1LD_0LD---_1RE1LF_0LB1RF_1RA0LD_0RG0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_20375_04 : ~halts (TM_from_str "1RB1RG_0RC1LD_1LD---_0RE1LE_1RA0LF_1LE0LD_0RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D G [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20375_05 : ~halts (TM_from_str "1RB1RG_0RC1LD_1LD1RA_0LE0RF_1RF0LB_0LA0RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20375_06 : ~halts (TM_from_str "1RB1RG_0RC1LD_1LD1RA_0LE1LF_1RB0LB_---1RG_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20375_07 : ~halts (TM_from_str "1RB1RG_0RC1LD_1LD1RE_0LE---_0RF0LB_0LA1RF_0LG0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=110110 d1a=11 *)
Lemma sbc7_20375_08 : ~halts (TM_from_str "1RB1RG_0RC1LD_1LD1RF_0LE0RA_0LF0LF_1RA0LB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [0] [1;0;0] [0] [1;0;0;1;1;0] [1;1;0;1;1;0] [1;0;0;1;0;0] [1;1] [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_20375_09 : ~halts (TM_from_str "1RB1RG_0RC1LD_1LD1RF_0LE0RA_1RD0LF_1RA0LB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_20375_10 : ~halts (TM_from_str "1RB1RG_0RC1LD_1RD0LC_0LE0RA_1LF0LE_1RD1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1RD_1LD0RC_0RE0LA_1RF0RE_1LD1RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_20375_11 : ~halts (TM_from_str "1RB1RG_0RC1LD_1RD0LC_0LE0RA_1LF0LE_1RG1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1RD_1LD0RC_0RE0LA_1RF0RE_1LG1RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20375_12 : ~halts (TM_from_str "1RB1RG_0RC1LD_1RD0LE_0LC1RF_1LC1RE_1RB0RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20375_13 : ~halts (TM_from_str "1RB1RG_0RC1LD_1RD0LE_0LC1RF_1LC1RE_1RF0RA_---0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A B [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_20375_14 : ~halts (TM_from_str "1RB1RG_0RC1LD_1RD0LF_0LE0RA_1LF0LE_1RD1LD_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_0LC1RD_1LD0RF_0RE0LA_1RF0RE_1LD1RD_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.
