(* SBC7_19267.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19267) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19267_00 : ~halts (TM_from_str "1RB0RG_1RC---_1RD0LE_1LC1RF_1LC1LE_1RG1RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A F [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001111 d1=111111 d1a=11 *)
Lemma sbc7_19267_01 : ~halts (TM_from_str "1RB0RG_1RC0LA_1LD1RA_0LA1LE_0LD0RF_---0LC_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A C [1] [1] [0;1;0;1] [1] [0;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_19267_02 : ~halts (TM_from_str "1RB0RG_1RC0LA_1LD1RE_1LB0LD_0LF0RA_0LD0RA_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RA_1RD1LE_1RB0RD_0RF0LA_0RD0LA_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_19267_03 : ~halts (TM_from_str "1RB0RG_1RC0LA_1RD0LE_1LC1RA_1LG0LF_---0LG_0RD1LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E D B [0] [0] [1] [0] [0;1;0] [0;1;1] [1;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19267_04 : ~halts (TM_from_str "1RB0RG_1RC0LB_0RD1LG_0LE1RF_1LB1LA_1RE---_1RD0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=101011 d1=101101 d1a=- *)
Lemma sbc7_19267_05 : ~halts (TM_from_str "1RB0RG_1RC0LB_1LD0RA_1LG0LE_---1RF_1LG1LC_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RB_1RD0LA_1RG0RE_---1LF_1RG1RC_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D G [0] [1] [1;1;0] [1] [1;0;1;0;1;1] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_19267_06 : ~halts (TM_from_str "1RB0RG_1RC0LC_0LC0RD_1RE1LE_0LF0RA_1LD0LF_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_1LC0RC_0RC0LD_1LE1RE_0RF0LA_1RD0RF_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_19267_07 : ~halts (TM_from_str "1RB0RG_1RC0LC_0LD0LA_0LE1LB_1RF---_0RA1LA_1RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [0] [1] [1;0] [1] [0;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=000010 d1=101010 d1a=101 *)
Lemma sbc7_19267_08 : ~halts (TM_from_str "1RB0RG_1RC0LC_0LD0LA_0LE1LB_1RF---_0RA1LF_1RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C C F [0] [1] [1;0] [1] [0;0;0;0;1;0] [1;0;1;0;1;0] [1;0;1;0;1;0] [1;0;1] [1;0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19267_09 : ~halts (TM_from_str "1RB0RG_1RC0LC_0LD0RA_1LE1RD_1RG0LF_---0LD_0LA1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C B [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19267_10 : ~halts (TM_from_str "1RB0RG_1RC0LC_0LD0RA_1LE1RD_1RG1LF_---0RB_0LC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19267_11 : ~halts (TM_from_str "1RB0RG_1RC0LC_0LD0RA_1LF1RE_1LF1RA_1RE0LA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=110101 d1=111101 d1a=111 *)
Lemma sbc7_19267_12 : ~halts (TM_from_str "1RB0RG_1RC0LC_0LD1RE_1RA0LE_0RA1LF_0LC0RA_1LF---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E E A [0] [1] [0;0;1] [1] [1;1;0;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19267_13 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD0LF_1LE1RB_0LB0RA_0RD1RD_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19267_14 : ~halts (TM_from_str "1RB0RG_1RC0LC_0RD0RF_1LE1RB_0LB0RA_0LD---_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
