(* SBC7_14508.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14508) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_14508_00 : ~halts (TM_from_str "1RB0RA_1LC1LD_0RG1LD_0LE0LF_0RA0LC_1RC---_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_0LG1RD_0RE0RF_0LA0RC_1LC---_1RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14508_01 : ~halts (TM_from_str "1RB0RA_1LC1LD_1LE0LD_0LC0LG_1RF0LA_0LA0RE_0RE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_1RE0RD_0RC0RG_1LF0RA_0RA0LE_0LE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F C D [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14508_02 : ~halts (TM_from_str "1RB0RA_1LC1LD_1RA0LD_1LC1RE_0LC0RF_1RG---_1RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14508_03 : ~halts (TM_from_str "1RB0RA_1LC1LD_1RB0LD_1LE1RA_1LF0LG_1LB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_1LB0RD_1RE1LA_1RF0RG_1RB0LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14508_04 : ~halts (TM_from_str "1RB0RA_1LC1LD_1RB0LD_1LE1RF_1LF0LG_1LB0RA_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RD_1LB0RD_1RE1LF_1RF0RG_1RB0LA_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14508_05 : ~halts (TM_from_str "1RB0RA_1LC1LE_0LF0LD_1RA1LG_---1RF_0RD0LE_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14508_06 : ~halts (TM_from_str "1RB0RA_1LC1LE_0LF0LD_1RA1LG_---1RF_0RD0RD_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_14508_07 : ~halts (TM_from_str "1RB0RA_1LC1LE_0LF0LD_1RA1LG_---1RF_1RC0RD_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D A [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_14508_08 : ~halts (TM_from_str "1RB0RA_1LC1LE_0RE0LD_1RA1LG_---1RF_1LE0RD_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G A D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_14508_09 : ~halts (TM_from_str "1RB0RA_1LC1LE_1RE0LD_1RA1LG_---1RF_0RD0RD_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14508_10 : ~halts (TM_from_str "1RB0RA_1LC1LF_---0LD_1LE1LE_1LA0LG_0LA1RF_0LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RF_---0RD_1RE1RE_1RA0RG_0RA1LF_0RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000001 d1=001001 d1a=001 *)
Lemma sbc7_14508_11 : ~halts (TM_from_str "1RB0RA_1LC1LF_0RA0LD_0LE0RG_1LF---_1RG1RD_0LA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B A [0] [1] [1;1;0] [1] [0;0;0;0;0;1] [0;0;1;0;0;1] [1;1;0;1;1;0] [0;0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14508_12 : ~halts (TM_from_str "1RB0RA_1LC1LF_0RA0LD_1LE---_1RA0LG_0LD0RF_0LC0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RF_0LA0RD_1RE---_1LA0RG_0RD0LF_0RC0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14508_13 : ~halts (TM_from_str "1RB0RA_1LC1LF_0RA0LD_1LE---_1RA0LG_0LD0RF_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RF_0LA0RD_1RE---_1LA0RG_0RD0LF_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14508_14 : ~halts (TM_from_str "1RB0RA_1LC1LF_0RB0LD_1LE---_1RA0LG_1LE1RA_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1RC1RF_0LB0RD_1RE---_1LA0RG_1RE1LA_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
