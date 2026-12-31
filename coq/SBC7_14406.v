(* SBC7_14406.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14406) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14406_00 : ~halts (TM_from_str "1RB0LG_1LC0RG_1RE0LD_0RB0LA_0RD0RF_1LE1RD_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14406_01 : ~halts (TM_from_str "1RB0LG_1LC0RG_1RE0LD_0RB1LF_---0RF_0LA0RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LG_1LE0RD_0LB1RF_---0LF_0RA0LB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14406_02 : ~halts (TM_from_str "1RB0LG_1LC0RG_1RE0LD_0RE1LF_1LC0RF_0LA0RB_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LG_1LE0RD_0LE1RF_1RC0LF_0RA0LB_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=110 d1=100 d1a=- *)
Lemma sbc7_14406_03 : ~halts (TM_from_str "1RB0LG_1LC0RG_1RE1LD_1LB0LE_0RE1RF_1RA0RB_---1LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C B F [1] [0] [1] [0] [1;1;0] [1;0;0] [1;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14406_04 : ~halts (TM_from_str "1RB0LG_1LC0RG_1RE1RD_0RE0LD_1RF0RD_1LA0RB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C D B [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=1111 d1a=111 *)
Lemma sbc7_14406_05 : ~halts (TM_from_str "1RB0LG_1LC0RG_1RG0LD_1LE1RB_0RF---_1RA0LB_0RA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1] [1] [0;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14406_06 : ~halts (TM_from_str "1RB0LG_1LC1LA_0RE1LD_1RE0RD_1LF1RD_---0LB_1LB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RA_0LE1RD_1LE0LD_1RF1LD_---0RB_1RB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E B G [1] [0] [1;1] [0] [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14406_07 : ~halts (TM_from_str "1RB0LG_1LC1LA_0RF0RD_1LE0RE_0LB1RC_---1RD_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RA_0LF0LD_1RE0LE_0RB1LC_---1LD_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D G B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14406_08 : ~halts (TM_from_str "1RB0LG_1LC1LA_1LD0RD_0LF0RE_0RC---_1RE1LA_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RA_1RD0LD_0RF0LE_0LC---_1LE1RA_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C G B [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14406_09 : ~halts (TM_from_str "1RB0LG_1LC1LA_1LE0LD_0LC0RA_1RF0LA_0LD0RE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RA_1RE0RD_0RC0LA_1LF0RA_0RD0LE_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14406_10 : ~halts (TM_from_str "1RB0LG_1LC1LA_1RD0LC_0LE0RA_1LC1LF_1LD0LA_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RA_1LD0RC_0RE0LA_1RC1RF_1RD0RA_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F C [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_14406_11 : ~halts (TM_from_str "1RB0LG_1LC1LB_0LA1LD_1LE0RA_1RF0LB_1RD0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RB_0RA1RD_1RE0LA_1LF0RB_1LD0LA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_14406_12 : ~halts (TM_from_str "1RB0LG_1LC1LB_0LA1LD_1LE1LC_1RF0LB_1RF0RA_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RB_0RA1RD_1RE1RC_1LF0RB_1LF0LA_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_14406_13 : ~halts (TM_from_str "1RB0LG_1LC1LB_0LA1LD_1LE1LC_1RF0LB_1RF0RA_0RF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RB_0RA1RD_1RE1RC_1LF0RB_1LF0LA_0LF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14406_14 : ~halts (TM_from_str "1RB0LG_1LC1LC_1LF1RD_0LA0RE_1LB1RE_1LD0LC_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RC_1RF1LD_0RA0LE_1RB1LE_1RD0RC_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
