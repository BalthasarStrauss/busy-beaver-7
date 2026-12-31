(* SBC7_12640.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12640) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12640_00 : ~halts (TM_from_str "1RB1RE_0RC1RG_1LD1RF_0LA0RB_1LA0LF_0RD0LB_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12640_01 : ~halts (TM_from_str "1RB1RE_1LC---_0LE0RD_0RF0LB_1RD1RB_1LC1RG_0RC1LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12640_02 : ~halts (TM_from_str "1RB1RE_1LC---_1LD1RC_1RA0LC_1RF1RF_0RD0RG_1RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_12640_03 : ~halts (TM_from_str "1RB1RE_1LC---_1RD1LC_0RG0LA_0LF1LG_0LC1LE_1RA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC---_1LD1RC_0LG0RA_0RF1RG_0RC1RE_1LA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A C E [1] [1] [0;0;1] [1] [0;0;1;0;1;0] [1;1;1;0;1;0] [0;0;1;0;0;1] [1;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12640_04 : ~halts (TM_from_str "1RB1RE_1LC0RF_1LD0LC_1RA0LC_0LE0RA_1RG---_1RD1LE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C B G [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1011 d1=1010 d1a=- *)
Lemma sbc7_12640_05 : ~halts (TM_from_str "1RB1RE_1LC1LD_0RG1LD_0LE0LF_0RA0LC_1RE---_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RD_0LG1RD_0RE0RF_0LA0RC_1LE---_1RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;0;1;1] [1;0;1;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1111 d1a=11 *)
Lemma sbc7_12640_06 : ~halts (TM_from_str "1RB1RE_1LC1LF_1LD1LC_1RE0LB_1LE0RA_0RC1LG_1LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_1RC1RF_1RD1RC_1LE0RB_1RE0LA_0LC1RG_1RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A D C [0] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1001 d1a=- *)
Lemma sbc7_12640_07 : ~halts (TM_from_str "1RB1RE_1LC1RD_---0LD_1LE0LF_1RB0RA_0RG1LC_1LG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B E [0] [1] [1;0] [1] [0;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12640_08 : ~halts (TM_from_str "1RB1RE_1LC1RF_0LA1RD_0RB0LC_0LF---_0RG0LD_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat A B G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=011111 d1=111111 d1a=1 *)
Lemma sbc7_12640_09 : ~halts (TM_from_str "1RB1RE_1LC1RF_0LD1LD_1RA0LB_1RD0LA_0RG---_1RE0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E D [1] [1] [1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1] [1;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12640_10 : ~halts (TM_from_str "1RB1RE_1RC---_1RD0LD_0RE0LD_1LF1RG_0LC0RD_0RF1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12640_11 : ~halts (TM_from_str "1RB1RE_1RC0LE_1RD0LC_1LB---_1RG0RF_1LB0RG_0RA1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_12640_12 : ~halts (TM_from_str "1RB1RE_1RC0LF_0RD0RG_1LE0RA_1LB---_1LC0LD_0RG0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B G C [1] [0] [1;0;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;0;1;0;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12640_13 : ~halts (TM_from_str "1RB1RE_1RC0RA_0LD1RE_0LA1LD_0RF0RB_1RG0LB_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12640_14 : ~halts (TM_from_str "1RB1RE_1RC0RC_1RD1RF_0LA0RA_0LF0LB_0LA0RG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat F A D [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
