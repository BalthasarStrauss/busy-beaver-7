(* SBC7_15044.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15044) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15044_00 : ~halts (TM_from_str "1RB0RF_1LC1LA_1RG0LD_1RE0LG_1RB---_0RE1RC_1RB0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G C E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15044_01 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RD0LB_1LC0RE_1RA1RC_0RD0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15044_02 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RD0LB_1LC0RE_1RA1RC_0RD0RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15044_03 : ~halts (TM_from_str "1RB0RF_1LC1LB_1RD0LB_1LC0RE_1RA1RC_0RD1RG_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_15044_04 : ~halts (TM_from_str "1RB0RF_1LC1LC_0RA0LD_1RE1LE_1RA0LE_1RG---_1LE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E F C [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=101 *)
Lemma sbc7_15044_05 : ~halts (TM_from_str "1RB0RF_1LC1LC_1LF0LD_1LE---_0RA1LC_0LG0RG_1RE0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RC_1RF0RD_1RE---_0LA1RC_0RG0LG_1LE0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C F [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15044_06 : ~halts (TM_from_str "1RB0RF_1LC1LC_1RE1LD_0LE0LC_1RF1RA_0RG0RB_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_15044_07 : ~halts (TM_from_str "1RB0RF_1LC1LC_1RE1LD_0LE0LC_1RF1RA_1RG0RB_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_15044_08 : ~halts (TM_from_str "1RB0RF_1LC1LC_1RF1LD_0LE0LC_1LF1RA_1RG1RE_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [0;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;1;0;1;0;1] (@nil Sym) [1;1;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_15044_09 : ~halts (TM_from_str "1RB0RF_1LC1LC_1RF1LD_0LE0LC_1RA0LF_1RG1RE_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G A [0] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15044_10 : ~halts (TM_from_str "1RB0RF_1LC1LD_0LD0LB_0LE0RD_1RA0LF_0LB1LG_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RD_0RD0RB_0RE0LD_1LA0RF_0RB1RG_1RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat B B E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15044_11 : ~halts (TM_from_str "1RB0RF_1LC1LD_0RA0RB_1LE1LD_1RA0LD_1RG1RE_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_15044_12 : ~halts (TM_from_str "1RB0RF_1LC1LD_0RG1LD_0LE0LF_0RA0LC_1RC---_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RD_0LG1RD_0RE0RF_0LA0RC_1LC---_1RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_15044_13 : ~halts (TM_from_str "1RB0RF_1LC1LD_1LE0RD_1RA0LC_1LD1LG_1LC1RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_1RC1RD_1RE0LD_1LA0RC_1RD1RG_1RC1LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C G [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15044_14 : ~halts (TM_from_str "1RB0RF_1LC1LD_1RD0LB_1LC0RE_1RA1RC_0RD0RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
