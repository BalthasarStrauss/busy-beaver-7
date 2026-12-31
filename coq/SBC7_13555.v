(* SBC7_13555.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13555) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13555_00 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LD---_0LE1LD_1RE1RF_0RA0RG_1RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13555_01 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LD---_0LE1LD_1RE1RF_0RA0RG_1RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F B [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1111 d1=1011 d1a=- *)
Lemma sbc7_13555_02 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LD0LE_1RG1LE_1LF0RD_0RA1LC_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RF_1RD0RE_1LG1RE_1RF0LD_0LA1RC_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [0] [1] [1;0] [1] [1;1;1;1] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13555_03 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LD0RA_0LE0LA_1RA1LD_0RC0RG_1RF---") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D F A [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13555_04 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LD0RA_1LE0LD_1RE0RB_1RC0RG_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D C B [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13555_05 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LD1LG_0LE1LD_1RA0LC_---0RE_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0RF_1RD1RG_0RE1RD_1LA0RC_---0LE_1LB0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D E [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13555_06 : ~halts (TM_from_str "1RB0LC_1RC0LF_1LD1RB_0LG0LE_---1LF_0RA0RF_1RA0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G B C [0] [1] [1;0;0] [1] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13555_07 : ~halts (TM_from_str "1RB0LC_1RC0LG_0RD1RE_1RE---_1RF0RF_1LB0RA_0LA1LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13555_08 : ~halts (TM_from_str "1RB0LC_1RC0LG_1LA1LD_1LB1RE_---0RF_1RA0RD_0LF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G F E [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13555_09 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD0LG_0LF1LE_0RA0LD_1LA0RA_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD0RG_0RF1RE_0LA0RD_1RA0LA_---1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13555_10 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD0RD_1LE0RE_1LB0RF_1LB0LG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD0LD_1RE0LE_1RB0LF_1RB0RG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_13555_11 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1LA_0RB1LE_0RE0LF_1LG---_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD1RA_0LB1RE_0LE0RF_1RG---_1LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=10011 d1=10010 d1a=1 *)
Lemma sbc7_13555_12 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1LE_0LA1LC_0LF0RB_0RD0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD1RE_0RA1RC_0RF0LB_0LD0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [1] [0;0] [1] [1;0;0;1;1] [1;0;0;1;0] [0;0;1;0;1] [1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=10011 d1=10010 d1a=1 *)
Lemma sbc7_13555_13 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1LE_0LA1LC_0LF0RB_0RD1LG_1LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD1RE_0RA1RC_0RF0LB_0LD1RG_1RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [1] [0;0] [1] [1;0;0;1;1] [1;0;0;1;0] [0;0;1;0;1] [1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=10011 d1=10010 d1a=1 *)
Lemma sbc7_13555_14 : ~halts (TM_from_str "1RB0LC_1RC0RA_1LD1LE_0LA1LC_0LF0RB_1RB0LG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LA_1RD1RE_0RA1RC_0RF0LB_1LB0RG_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [1] [0;0] [1] [1;0;0;1;1] [1;0;0;1;0] [0;0;1;0;1] [1] [0;0;1;1] 15000%N. Qed.
