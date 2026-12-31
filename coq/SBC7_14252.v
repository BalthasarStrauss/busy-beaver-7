(* SBC7_14252.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14252) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14252_00 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RD0LB_0RG1RE_1RF1RA_0RC0RE_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14252_01 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RD0LB_0RG1RE_1RF1RA_0RC0RE_1LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14252_02 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RD0LB_0RG1RE_1RF1RA_0RC0RE_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14252_03 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RD0LB_1LB1RE_1RF---_0RC0RG_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14252_04 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RD0LB_1RB1RE_1RF---_0RC0RG_1RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14252_05 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RD0LB_1RG1RE_1RF1RA_0RC0RE_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14252_06 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RD0LB_1RG1RE_1RF1RA_0RC0RE_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=10011 d1=11111 d1a=111 *)
Lemma sbc7_14252_07 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RE1LD_0LC0RG_1LA0LE_1LE1LG_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LB_1LE1RD_0RC0LG_1RA0RE_1RE1RG_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [1] [0] [1;1;1] [0] [1;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_14252_08 : ~halts (TM_from_str "1RB0LF_1LC1RB_1RF1RD_---1RE_1RC1RG_0LE1LA_0RB0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A G B [1] [1] [0;1] [1] [1;1;0;1] [1;1;1;1] [0;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14252_09 : ~halts (TM_from_str "1RB0LF_1LC1RC_0LE0LD_1LA0RB_---0RA_0LG0RA_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LC_0RE0RD_1RA0LB_---0LA_0RG0LA_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14252_10 : ~halts (TM_from_str "1RB0LF_1LC1RC_0LE0LD_1LA0RB_---0RA_0LG0RD_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LC_0RE0RD_1RA0LB_---0LA_0RG0LD_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14252_11 : ~halts (TM_from_str "1RB0LF_1LC1RC_0LE0LD_1LA0RB_---0RA_0LG0RD_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LC_0RE0RD_1RA0LB_---0LA_0RG0LD_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14252_12 : ~halts (TM_from_str "1RB0LF_1LC1RC_0LE0LD_1LA0RB_---0RA_0LG0RF_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LC_0RE0RD_1RA0LB_---0LA_0RG0LF_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14252_13 : ~halts (TM_from_str "1RB0LF_1LC1RC_0LE0LD_1LA0RB_---0RA_0LG0RF_1RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LC_0RE0RD_1RA0LB_---0LA_0RG0LF_1LC0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14252_14 : ~halts (TM_from_str "1RB0LF_1LC1RC_0LE0LD_1LA0RB_---0RA_0LG1RC_0RA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC1LC_0RE0RD_1RA0LB_---0LA_0RG1LC_0LA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
