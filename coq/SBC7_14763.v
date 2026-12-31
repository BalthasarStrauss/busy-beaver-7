(* SBC7_14763.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14763) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1011 d1a=1 *)
Lemma sbc7_14763_00 : ~halts (TM_from_str "1RB0RD_1LC0RC_1RG1LD_0LE1RE_0RF0LB_1LB1RA_---1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LC_1LG1RD_0RE1LE_0LF0RB_1RB1LA_---1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C E [0] [1] [1;0] [1] [0;0;1;1] [1;0;1;1] [1;0;1;0] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14763_01 : ~halts (TM_from_str "1RB0RD_1LC0RD_---1RA_1LE0RE_0LF1LG_1RA0LE_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LD_---1LA_1RE0LE_0RF1RG_1LA0RE_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E F [1] [0] [1;0;1] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [1;0;1;1;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14763_02 : ~halts (TM_from_str "1RB0RD_1LC0RD_---1RB_1LE0RE_0LF1LG_1RA0LE_0LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LD_---1LB_1RE0LE_0RF1RG_1LA0RE_0RA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F A [0] [0] [1;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14763_03 : ~halts (TM_from_str "1RB0RD_1LC0RD_1LA0LC_0RE1LG_1LD0LF_1RA0RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LD_1RA0RC_0LE1RG_1RD0RF_1LA0LD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_14763_04 : ~halts (TM_from_str "1RB0RD_1LC0RD_1LG1RB_0RE1RA_1RF0LB_1RC1LF_---1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D A [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=10101 d1=11101 d1a=- *)
Lemma sbc7_14763_05 : ~halts (TM_from_str "1RB0RD_1LC0RE_---0LD_1LA0LE_1RF1LG_1RA0RF_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B F [0] [1] [1;0;0] [1] [1;0;1;0;1] [1;1;1;0;1] [1;0;1;0;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14763_06 : ~halts (TM_from_str "1RB0RD_1LC0RE_0RA0LD_1LA1LF_0LC1LF_0LG---_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_0LA0RD_1RA1RF_0RC1RF_0RG---_0RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14763_07 : ~halts (TM_from_str "1RB0RD_1LC0RE_0RA0LD_1LA1LF_0LC1LF_0LG---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_0LA0RD_1RA1RF_0RC1RF_0RG---_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14763_08 : ~halts (TM_from_str "1RB0RD_1LC0RE_0RA0LD_1LA1LF_0LC1LF_0LG---_0LC0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_0LA0RD_1RA1RF_0RC1RF_0RG---_0RC0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14763_09 : ~halts (TM_from_str "1RB0RD_1LC0RE_0RA0LD_1LA1LF_1RB1LF_0LG---_0LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_0LA0RD_1RA1RF_1LB1RF_0RG---_0RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14763_10 : ~halts (TM_from_str "1RB0RD_1LC0RE_0RA1LD_1LA0LG_1LF0RE_0LC1RB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LE_0LA1RD_1RA0RG_1RF0LE_0RC1LB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14763_11 : ~halts (TM_from_str "1RB0RD_1LC0RE_0RD0LB_0RA0LE_0LF0RG_1RC1RB_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A D [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14763_12 : ~halts (TM_from_str "1RB0RD_1LC0RE_0RD0LB_0RA0LE_0LF1RG_1RC1RB_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D E [0] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14763_13 : ~halts (TM_from_str "1RB0RD_1LC0RE_0RD0LB_0RA0LE_0LF1RG_1RC1RB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A D [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14763_14 : ~halts (TM_from_str "1RB0RD_1LC0RE_0RD0LB_0RA0LE_1LF0RG_1RA0LB_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D E [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.
