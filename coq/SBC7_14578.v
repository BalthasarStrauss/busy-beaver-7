(* SBC7_14578.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14578) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14578_00 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LA1LD_1LE0LC_1LF0RB_0RG---_0RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LG_0RA1RD_1RE0RC_1RF0LB_0LG---_0LC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14578_01 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LA1LD_1LE0LC_1LF1LF_0RA---_0RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LG_0RA1RD_1RE0RC_1RF1RF_0LA---_0LC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_14578_02 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LA1LD_1LE0LC_1LF1LF_0RG---_0RC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LG_0RA1RD_1RE0RC_1RF1RF_0LG---_0LC0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A C [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=1010 d1=0010 d1a=- *)
Lemma sbc7_14578_03 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LB1RD_1LF0LE_1LA1LD_1RA0LD_1RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LG_0RB1LD_1RF0RE_1RA1RD_1LA0RD_1LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E D [1] [0] [1] [0] [1;0;1;0] [0;0;1;0] [1;1;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=101 d1=111 d1a=- *)
Lemma sbc7_14578_04 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LD1RA_---1LE_1LF0LA_0LG0RD_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [1] [1] [1] [1;0;1] [1;1;1] [1;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=101 d1=111 d1a=- *)
Lemma sbc7_14578_05 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LD1RA_---1LE_1LF0LA_0LG1LF_1RB1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [1] [1] [1] [1] [1;0;1] [1;1;1] [1;1;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14578_06 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LF0LD_1LE1RB_1RA0LD_---1RA_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14578_07 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LF0LD_1LE1RD_1RA0LD_---1RA_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14578_08 : ~halts (TM_from_str "1RB0RB_1LC1RG_0LF1RD_1RA0LE_1LD1RE_---1RA_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=0111 d1a=1 *)
Lemma sbc7_14578_09 : ~halts (TM_from_str "1RB0RB_1LC1RG_1LA0LD_1LE0LC_1LF1RA_0RE---_1LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LB_1RC1LG_1RA0RD_1RE0RC_1RF1LA_0LE---_1RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [0] [1;0] [0] [0;1;1;0] [0;1;1;1] [1;0;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14578_10 : ~halts (TM_from_str "1RB0RB_1LC1RG_1LF0LD_1LE1RB_1RA0LD_---1RD_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14578_11 : ~halts (TM_from_str "1RB0RB_1LC1RG_1LF0LD_1LE1RB_1RA1RC_---1RD_0RE0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14578_12 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RB1RD_---0LE_1RA0LF_1LE1RF_1RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14578_13 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RB1RD_1LF1RE_0LC---_1RA0LD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14578_14 : ~halts (TM_from_str "1RB0RB_1LC1RG_1RB1RD_1LF1RE_1LF---_1RA0LD_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.
