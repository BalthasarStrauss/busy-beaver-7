(* SBC7_14037.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14037) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=101 d1a=101 *)
Lemma sbc7_14037_00 : ~halts (TM_from_str "1RB0LE_1LC1LA_---0LD_1LA1LG_0RE1RF_1RA0RE_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RA_---0RD_1RA1RG_0LE1LF_1LA0LE_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A C G [1] [0] [1] [0] [1;0;0] [1;0;1] [1;1;1] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14037_01 : ~halts (TM_from_str "1RB0LE_1LC1LA_0LE0LD_1RE0LA_1RB1RF_0RG---_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=101001 d1=001001 d1a=01 *)
Lemma sbc7_14037_02 : ~halts (TM_from_str "1RB0LE_1LC1LA_0LF0LD_1LA---_1RF0LB_0RG1LD_0RA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RA_0RF0RD_1RA---_1LF0RB_0LG1RD_0LA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C A C [0] [1] [0;1;0] [1] [1;0;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] [0;1] [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_14037_03 : ~halts (TM_from_str "1RB0LE_1LC1LA_0LG1LD_1LA---_0RF0RG_0LB1RA_1RE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RA_0RG1RD_1RA---_0LF0LG_0RB1LA_1LE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E E D [1] [0] [0;1] [0] [1;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_14037_04 : ~halts (TM_from_str "1RB0LE_1LC1LA_0RB0LD_1RE0LA_1RB1RF_0RG---_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D F [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14037_05 : ~halts (TM_from_str "1RB0LE_1LC1LA_0RG0LD_1RE0LA_1RB0RF_0LG---_1RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=010011 d1=010101 d1a=- *)
Lemma sbc7_14037_06 : ~halts (TM_from_str "1RB0LE_1LC1LA_1RF1RD_---0LB_1LF0RB_0LB0RG_0RE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RA_1LF1LD_---0RB_1RF0LB_0RB0LG_0LE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B F A [0] [1] [0;0;1] [1] [0;1;0;0;1;1] [0;1;0;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_14037_07 : ~halts (TM_from_str "1RB0LE_1LC1LB_0LE0LD_1LB1LB_0LF0RF_1RG---_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RB_0RE0RD_1RB1RB_0RF0LF_1LG---_0RE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_14037_08 : ~halts (TM_from_str "1RB0LE_1LC1LB_0LE0LD_1LB1LB_0LF0RF_1RG---_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RB_0RE0RD_1RB1RB_0RF0LF_1LG---_1RG1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [1] [1] [1;0] [1] [1;1;0;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_14037_09 : ~halts (TM_from_str "1RB0LE_1LC1LB_0LE0LD_1LB1RB_0LF0RF_1RG---_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RB_0RE0RD_1RB1LB_0RF0LF_1LG---_0RE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=1 *)
Lemma sbc7_14037_10 : ~halts (TM_from_str "1RB0LE_1LC1LB_0LE0LD_1LB1RB_0LF0RF_1RG---_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RB_0RE0RD_1RB1LB_0RF0LF_1LG---_1RG1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=001001 d1a=- *)
Lemma sbc7_14037_11 : ~halts (TM_from_str "1RB0LE_1LC1LD_1LE1LA_1RA0RD_1LF0LE_0LG---_1RA0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RD_1RE1RA_1LA0LD_1RF0RE_0RG---_1LA0RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D C F [0] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14037_12 : ~halts (TM_from_str "1RB0LE_1LC1LD_1RA0RB_0LC0RD_---1LF_0LG1LA_1RB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RD_1LA0LB_0RC0LD_---1RF_0RG1RA_1LB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14037_13 : ~halts (TM_from_str "1RB0LE_1LC1LD_1RA0RB_0LC0RD_0LC1LF_0LA0LG_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RD_1LA0LB_0RC0LD_0RC1RF_0RA0RG_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14037_14 : ~halts (TM_from_str "1RB0LE_1LC1LD_1RA0RB_0LC0RD_0LC1LF_0LA1LG_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RD_1LA0LB_0RC0LD_0RC1RF_0RA1RG_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
