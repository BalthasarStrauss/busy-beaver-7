(* SBC7_13766.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13766) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13766_00 : ~halts (TM_from_str "1RB0LD_1RC0RD_1RD1RG_1RE1LF_1LB0LF_0LC0RB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_13766_01 : ~halts (TM_from_str "1RB0LD_1RC0RE_0LA---_1RE0LD_1RF0LG_1LE0RA_0RF1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_13766_02 : ~halts (TM_from_str "1RB0LD_1RC0RE_0LA---_1RE1RC_1RF0LG_1LE0RA_0RF1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13766_03 : ~halts (TM_from_str "1RB0LD_1RC0RE_0LD---_0RF1LE_0LG0RF_1LA0RC_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_0RD---_0LF1RE_0RG0LF_1RA0LC_1LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13766_04 : ~halts (TM_from_str "1RB0LD_1RC0RE_0LD---_0RF1LE_0LG0RF_1LA0RF_1RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_0RD---_0LF1RE_0RG0LF_1RA0LF_1LF0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_13766_05 : ~halts (TM_from_str "1RB0LD_1RC0RE_0LD---_1RE0LD_1RF0LG_1LE0RA_0RF1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_13766_06 : ~halts (TM_from_str "1RB0LD_1RC0RE_0LD1RF_1LA1LE_1RB0LA_1LD0RG_0LA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_0RD1LF_1RA1RE_1LB0RA_1RD0LG_0RA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D A [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_13766_07 : ~halts (TM_from_str "1RB0LD_1RC0RE_0LD1RF_1LA1LE_1RB0LA_1LD0RG_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_0RD1LF_1RA1RE_1LB0RA_1RD0LG_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G D A [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13766_08 : ~halts (TM_from_str "1RB0LD_1RC0RE_0LD1RG_0RF1LE_---1LF_1LB0LC_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13766_09 : ~halts (TM_from_str "1RB0LD_1RC0RE_0LD1RG_0RF1LE_---1LF_1LB1RA_1RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B G C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13766_10 : ~halts (TM_from_str "1RB0LD_1RC0RE_0LD1RG_1LA1RD_1LF---_1RC0RC_0RA0RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_13766_11 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA---_1RE0LD_1RF0LG_1LE0RA_0RF1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13766_12 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA---_1RF1LE_0RF1RA_0RG0LB_1LC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_13766_13 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0LF_0LC0LB_1RF---_1LF0RG_1LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0RF_0RC0RB_1LF---_1RF0LG_1RD1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D B [1] [0] [0] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=011101 d1a=01 *)
Lemma sbc7_13766_14 : ~halts (TM_from_str "1RB0LD_1RC0RE_1LA0LF_1LG0RA_1RF0RA_1LC1RC_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC0LE_1RA0RF_1RG0LA_1LF0LA_1RC1LC_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E C A [0] [1] [1;0;0] [1] [0;0;1;1;0;1] [0;1;1;1;0;1] [1;0;0;1;0;0] [0;1] [1;1;0;1] 15000%N. Qed.
