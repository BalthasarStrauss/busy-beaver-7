(* SBC7_13735.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13735) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13735_00 : ~halts (TM_from_str "1RB0LD_1LC1LF_1LE0RD_1LF0RB_0RA---_1RG0LG_0LA1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RF_1RE0LD_1RF0LB_0LA---_1LG0RG_0RA1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13735_01 : ~halts (TM_from_str "1RB0LD_1LC1LF_1RA1LD_1LE1LG_1LF---_0LC0RF_0LB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RF_1LA1RD_1RE1RG_1RF---_0RC0LF_0RB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G C [0] [1] [0] [1] [0;0;1] [1;1;1] [0;0;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13735_02 : ~halts (TM_from_str "1RB0LD_1LC1LF_1RA1LD_1LE1LG_1LF---_0LC0RF_1RD0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RF_1LA1RD_1RE1RG_1RF---_0RC0LF_1LD0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F G C [0] [1] [0] [1] [0;0;1] [1;1;1] [0;0;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_13735_03 : ~halts (TM_from_str "1RB0LD_1LC1LG_0RA0LD_1LE---_1RF0LF_0LC0RA_1LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RG_0LA0RD_1RE---_1LF0RF_0RC0LA_1RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [1] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_13735_04 : ~halts (TM_from_str "1RB0LD_1LC1LG_0RE1LD_1LB1LE_1RA0LF_1RC0LB_---0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RG_0LE1RD_1RB1RE_1LA0RF_1LC0RB_---0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E C E [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=010 d1=011 d1a=- *)
Lemma sbc7_13735_05 : ~halts (TM_from_str "1RB0LD_1LC1LG_0RF0LD_1RE0LB_0RC---_1RG1RE_1RA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B F C [0] [0] [0] [0] [0;1;0] [0;1;1] [0;1;0] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13735_06 : ~halts (TM_from_str "1RB0LD_1LC1LG_1LD0RD_0LF0RE_0RC---_1RE1LA_0RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1RG_1RD0LD_0RF0LE_0LC---_1LE1RA_0LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_13735_07 : ~halts (TM_from_str "1RB0LD_1LC1LG_1RF0LD_1LE1RF_0RD1LA_0RA---_1RC1RG") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A C B [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13735_08 : ~halts (TM_from_str "1RB0LD_1LC1RA_---0RA_1RE0LG_1RF0LC_1LA0RD_1LA1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13735_09 : ~halts (TM_from_str "1RB0LD_1LC1RA_1LA1LD_0LE0RF_0RB1LC_0RG---_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LA_1RA1RD_0RE0LF_0LB1RC_0LG---_1LB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A E [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_13735_10 : ~halts (TM_from_str "1RB0LD_1LC1RA_1LA1LD_0LE0RF_0RB1LC_0RG---_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LA_1RA1RD_0RE0LF_0LB1RC_0LG---_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A E [1] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13735_11 : ~halts (TM_from_str "1RB0LD_1LC1RB_---1LD_1LA1RE_0LF0RB_1LD1LG_1LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LB_---1RD_1RA1LE_0RF0LB_1RD1RG_1RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_13735_12 : ~halts (TM_from_str "1RB0LD_1LC1RB_0LD1LD_0LE0LC_0LF0RF_1RG---_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LB_0RD1RD_0RE0RC_0RF0LF_1LG---_0LF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B D C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13735_13 : ~halts (TM_from_str "1RB0LD_1LC1RB_0RG1LD_0LE0RE_1RF0RB_1LG0LF_---1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LB_0LG1RD_0RE0LE_1LF0LB_1RG0RF_---1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A G [1] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=100 d1=111 d1a=111 *)
Lemma sbc7_13735_14 : ~halts (TM_from_str "1RB0LD_1LC1RB_1LA1LD_0LE0RE_1RF0RB_0LG0LF_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LB_1RA1RD_0RE0LE_1LF0LB_0RG0RF_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B A G [1] [1] [1] [1] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0;0] 15000%N. Qed.
