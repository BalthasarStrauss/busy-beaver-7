(* SBC7_16654.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16654) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16654_00 : ~halts (TM_from_str "1RB1RB_1RC1LD_1RD0RG_0LE---_1RF1LE_0LA0RB_0RF0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16654_01 : ~halts (TM_from_str "1RB1RB_1RC1LE_0RD0LD_1LE1RF_0LB0RC_0RE1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16654_02 : ~halts (TM_from_str "1RB1RB_1RC1LE_0RD0LE_1LE0LG_0LB0RF_0RG0LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [1] [0;0] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_16654_03 : ~halts (TM_from_str "1RB1RB_1RC1LE_1LD0LG_1LF1LB_0LC1RE_0RG---_0LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RE_1RD0RG_1RF1RB_0RC1LE_0LG---_0RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B E G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_16654_04 : ~halts (TM_from_str "1RB1RB_1RC1LE_1LD0RA_1LE0LD_1LF0LG_1LB---_1LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1RE_1RD0LA_1RE0RD_1RF0RG_1RB---_1RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D G [1] [0] [1;0;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16654_05 : ~halts (TM_from_str "1RB1RB_1RC1LE_1RD1LD_0LB0RG_1RF1LE_---0RC_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_16654_06 : ~halts (TM_from_str "1RB1RB_1RC1LF_1RD1RG_1LE0RE_0RA0LB_0LD1RE_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A C [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=111101 d1=111111 d1a=- *)
Lemma sbc7_16654_07 : ~halts (TM_from_str "1RB1RB_1RC1RA_1RD0RB_1LE0RG_1LB1LF_1RD1LD_---0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D C B [1] [1] [1;1;0] [1] [1;1;1;1;0;1] [1;1;1;1;1;1] [1;1;0;1;1;0] (@nil Sym) [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16654_08 : ~halts (TM_from_str "1RB1RB_1RC1RC_0RD0RG_1LE0RB_0RF0LD_1RA1LG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16654_09 : ~halts (TM_from_str "1RB1RB_1RC1RD_0RD0LD_1LE1RF_0LB0RC_0RE1RG_1LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16654_10 : ~halts (TM_from_str "1RB1RB_1RC1RD_0RD0LE_1LE1LG_0LB0RF_0RC0LD_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16654_11 : ~halts (TM_from_str "1RB1RB_1RC1RD_0RD0RB_1RE0LC_0LF---_1RA0LG_1LF1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G C D [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16654_12 : ~halts (TM_from_str "1RB1RB_1RC1RE_0RD0RG_1LE0RB_0LF0LD_0RG0LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G B [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_16654_13 : ~halts (TM_from_str "1RB1RB_1RC1RE_0RD0RG_1LE0RB_0LF0LD_1RB0LD_1RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B G [1] [1] [0;0] [1] [1;0;1;1] [1;0;1;0] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=001010 d1=011010 d1a=01 *)
Lemma sbc7_16654_14 : ~halts (TM_from_str "1RB1RB_1RC1RE_1LD0RA_1RC0LE_1LC0LF_1LE1LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1LC1LE_1RD0LA_1LC0RE_1RC0RF_1RE1RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F G [1] [0] [0;1;1] [0] [0;0;1;0;1;0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;1] [1;0;1;0] 15000%N. Qed.
