(* SBC7_17680.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17680) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17680_00 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LA0RD_0LB1RE_0LC---_1LE0RC_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RA0LD_0RB1LE_0RC---_1RE0LC_0RC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F C A [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_17680_01 : ~halts (TM_from_str "1RB0LG_1LC0RF_1LE1LD_0LE0RD_1LA0LD_0RG---_1LF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LF_1RE1RD_0RE0LD_1RA0RD_0LG---_1RF1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D G [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_17680_02 : ~halts (TM_from_str "1RB0LG_1LC0RG_---0LD_0LE0RC_1LF1LD_1RB0LA_0RA1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LG_---0RD_0RE0LC_1RF1RD_1LB0RA_0LA1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A E D [0] [0] [0;1;0] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17680_03 : ~halts (TM_from_str "1RB0LG_1LC0RG_0LA1LD_0RE1LF_1LG1LF_1LA---_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LG_0RA1RD_0LE1RF_1RG1RF_1RA---_0RB0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17680_04 : ~halts (TM_from_str "1RB0LG_1LC0RG_0RA0LD_1LE---_1RF1LC_0LB0RA_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC0LG_0LA0RD_1RE---_1LF1RC_0RB0LA_0RC1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17680_05 : ~halts (TM_from_str "1RB0LG_1LC1LB_1RD1LC_1LE0RC_---0LF_1LA1LA_0LE1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RB_1LD1RC_1RE0LC_---0RF_1RA1RA_0RE1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=101111 d1=111111 d1a=- *)
Lemma sbc7_17680_06 : ~halts (TM_from_str "1RB0LG_1LC1LD_1RE0RD_1LA1LB_0RD0RF_1LG1RE_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_1LE0LD_1RA1RB_0LD0LF_1RG1LE_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat E E D [1] [0] [0;1;0;1] [0] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=101 *)
Lemma sbc7_17680_07 : ~halts (TM_from_str "1RB0LG_1LC1LD_1RF0LD_1LA1RE_---0RC_1RB0RF_1LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RD_1LF0RD_1RA1LE_---0LC_1LB0LF_1RB1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B G D [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_17680_08 : ~halts (TM_from_str "1RB0LG_1LC1LE_1RF0LD_1LE1LE_0LC1LB_0RG1RA_---0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1RE_1LF0RD_1RE1RE_0RC1RB_0LG1LA_---0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_17680_09 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LE1RD_---0RB_1RB1LF_0LE0LA_1LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LB_1RE1LD_---0LB_1LB1RF_0RE0RA_1RD1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B A F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17680_10 : ~halts (TM_from_str "1RB0LG_1LC1RB_1LE1RD_---0RB_1RB1LF_0LE0LA_1LD1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LB_1RE1LD_---0LB_1LB1RF_0RE0RA_1RD1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F G [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17680_11 : ~halts (TM_from_str "1RB0LG_1LC1RD_0RA0LD_0LE---_1LF0RC_0RG0LB_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LD_0LA0RD_0RE---_1RF0LC_0LG0RB_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17680_12 : ~halts (TM_from_str "1RB0LG_1LC1RD_0RA0LD_0LE1LG_1LF0RC_0RD0LB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LD_0LA0RD_0RE1RG_1RF0LC_0LD0RB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D B [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17680_13 : ~halts (TM_from_str "1RB0LG_1LC1RD_1LA0LC_0LD1RE_0LF---_0LC0RG_1RA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LD_1RA0RC_0RD1LE_0RF---_0RC0LG_1LA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C G [1] [0] [1;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17680_14 : ~halts (TM_from_str "1RB0LG_1LC1RE_0RA0LD_1LA---_0LF1LG_0RG0RG_0LC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1RC1LE_0LA0RD_1RA---_0RF1RG_0LG0LG_0RC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.
