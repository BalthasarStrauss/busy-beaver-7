(* SBC7_13049.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13049) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13049_00 : ~halts (TM_from_str "1RB0LA_1LC1RG_0LF0RD_0RB0RE_0LB---_1RD0LA_0RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_13049_01 : ~halts (TM_from_str "1RB0LA_1RC---_1RD1LD_1LE0RG_0LF0RC_0LG0LD_1LB0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC---_1LD1RD_1RE0LG_0RF0LC_0RG0RD_1RB0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E F [1] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_13049_02 : ~halts (TM_from_str "1RB0LA_1RC0LC_0RD0LE_1LE1RF_0LB1RG_0RA0RE_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C C F [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_13049_03 : ~halts (TM_from_str "1RB0LA_1RC0RD_0LD0RF_1LF1LE_1RG0LF_0LB0RE_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1LC0LD_0RD0LF_1RF1RE_1LG0RF_0RB0LE_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B F [1] [0] [0;1] [0] [1;0;1;0] [1;1;1;0] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13049_04 : ~halts (TM_from_str "1RB0LA_1RC1RD_0LD1LE_0RE1LA_1RF0RB_1RG0LA_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13049_05 : ~halts (TM_from_str "1RB0LB_0LB0LC_0LD1LE_1RE1LF_0RF---_1LG0RC_0LD1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RB0RC_0RD1RE_1LE1RF_0LF---_1RG0LC_0RD1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1100 d1=0100 d1a=- *)
Lemma sbc7_13049_06 : ~halts (TM_from_str "1RB0LB_0LB0RC_1RD1LD_0LE0LF_1LC0LE_0RG1RF_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RB0LC_1LD1RD_0RE0RF_1RC0RE_0LG1LF_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [1] [0] [1;0] [0] [1;1;0;0] [0;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_13049_07 : ~halts (TM_from_str "1RB0LB_0LC---_1RD0LD_0RE1LD_1LB1RF_1RG0RA_1RC0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat C E G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13049_08 : ~halts (TM_from_str "1RB0LB_0LC---_1RD0RB_0RE0RG_0RF0RD_0LG1RC_1LF0LA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat A E D [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13049_09 : ~halts (TM_from_str "1RB0LB_0LC0LB_0RD1RD_0RE---_1LF1RG_0LA0RD_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13049_10 : ~halts (TM_from_str "1RB0LB_0LC0LC_1RE1LD_1LB0RG_1RF---_0RD0LA_0LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RC_1LE1RD_1RB0LG_1LF---_0LD0RA_0RE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13049_11 : ~halts (TM_from_str "1RB0LB_0LC0LD_1RG1RD_0RE0RC_1LF1RA_0LA0RD_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13049_12 : ~halts (TM_from_str "1RB0LB_0LC0LE_1RG0LD_0RE0RC_1LF1RA_1LG---_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RE_1LG0RD_0LE0LC_1RF1LA_1RG---_0LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C G [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_13049_13 : ~halts (TM_from_str "1RB0LB_0LC0LF_1LF0RD_1RE---_1RC1RA_1RC0RG_1LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RF_1RF0LD_1LE---_1LC1LA_1LC0LG_1RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B F B [1] [1] [1;1;0] [1] [0;1;1;0;1;0] [0;1;0;0;1;0] [1;1;0;1;1;0] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13049_14 : ~halts (TM_from_str "1RB0LB_0LC0LF_1RE1LD_1LB0RB_0RD0LA_0RG---_1LF1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0RF_1LE1RD_1RB0LB_0LD0RA_0LG---_1RF1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.
