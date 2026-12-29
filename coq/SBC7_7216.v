(* SBC7_7216.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7216) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_7216_00 : ~halts (TM_from_str "1RB1LB_0LC0LF_1RD1LB_0RE0RG_1LF1RC_0RA0LG_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_7216_01 : ~halts (TM_from_str "1RB1LB_0LC0LF_1RD1LB_0RE0RG_1LF1RC_0RA1LB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_7216_02 : ~halts (TM_from_str "1RB1LB_0LC0LF_1RD1LB_0RE0RG_1LF1RC_0RA1LF_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;0;1;1] [0;1;0;1] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_7216_03 : ~halts (TM_from_str "1RB1LB_0LC0LF_1RD1LB_0RE0RG_1LF1RC_0RA1RB_0RE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_7216_04 : ~halts (TM_from_str "1RB1LB_0LC0LF_1RG0RD_0LE---_1LF1RC_0RA0LF_0RE0RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011010 d1=001010 d1a=- *)
Lemma sbc7_7216_05 : ~halts (TM_from_str "1RB1LB_0LC0LG_0LG0RD_1RE---_0RF1RC_1LD0LC_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RG_0RG0LD_1LE---_0LF1LC_1RD0RC_1LA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E G B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;0;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011010 d1=001010 d1a=- *)
Lemma sbc7_7216_06 : ~halts (TM_from_str "1RB1LB_0LC0LG_0LG0RD_1RE---_1RF1RC_1RC0LB_1RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RG_0RG0LD_1LE---_1LF1LC_1LC0RB_1LA1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E G B (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;0;1;0] [0;0;1;0;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7216_07 : ~halts (TM_from_str "1RB1LB_0LC0LG_1LA0RD_1RE0LB_0RF0LA_1RC---_0LD0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RG_1RA0LD_1LE0RB_0LF0RA_1LC---_0RD0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7216_08 : ~halts (TM_from_str "1RB1LB_0LC0LG_1LA0RD_1RE0LB_0RF0LA_1RC---_0LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RG_1RA0LD_1LE0RB_0LF0RA_1LC---_0RD1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7216_09 : ~halts (TM_from_str "1RB1LB_0LC0LG_1LA0RD_1RE0LB_0RF0LA_1RC---_0RB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RG_1RA0LD_1LE0RB_0LF0RA_1LC---_0LB1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7216_10 : ~halts (TM_from_str "1RB1LB_0LC0LG_1LA0RD_1RE0LB_0RF0LA_1RC---_0RF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RG_1RA0LD_1LE0RB_0LF0RA_1LC---_0LF1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7216_11 : ~halts (TM_from_str "1RB1LB_0LC0LG_1LA0RD_1RE0LB_0RF0LA_1RC---_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RG_1RA0LD_1LE0RB_0LF0RA_1LC---_0LF1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7216_12 : ~halts (TM_from_str "1RB1LB_0LC0LG_1LA0RD_1RE0LB_0RF0LA_1RC---_1LA1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RG_1RA0LD_1LE0RB_0LF0RA_1LC---_1RA1LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_7216_13 : ~halts (TM_from_str "1RB1LB_0LC0LG_1LD0RD_1RE---_0RF1RE_1LF1LB_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RG_1RD0LD_1LE---_0LF1LE_1RF1RB_1RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_7216_14 : ~halts (TM_from_str "1RB1LB_0LC0LG_1LD1RD_0RE0LE_0RC1LF_0LG---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RB_0RC0RG_1RD1LD_0LE0RE_0LC1RF_0RG---_0RA0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E G C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;1;0] 15000%N. Qed.
