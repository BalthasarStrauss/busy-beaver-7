(* SBC7_19917.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19917) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19917_00 : ~halts (TM_from_str "1RB1LF_1RC---_1LD0RG_1LE0LD_1LF0LA_0RE0LC_0RE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD0LG_1RE0RD_1RF0RA_0LE0RC_0LE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D A [1] [0] [1;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19917_01 : ~halts (TM_from_str "1RB1LF_1RC---_1LD1LE_1RA0RC_0LA0RE_0LG0LB_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD1RE_1LA0LC_0RA0LE_0RG0RB_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19917_02 : ~halts (TM_from_str "1RB1LF_1RC---_1LD1RC_0LA1RE_1LA0RC_0LG0LB_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD1LC_0RA1LE_1RA0LC_0RG0RB_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19917_03 : ~halts (TM_from_str "1RB1LF_1RC---_1LD1RC_0LA1RE_1LA0RC_0LG0LB_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD1LC_0RA1LE_1RA0LC_0RG0RB_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_19917_04 : ~halts (TM_from_str "1RB1LF_1RC---_1LD1RD_0LA0RE_1RG1RD_0LD0LB_1LA0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1RD1LD_0RA0LE_1LG1LD_0RD0RB_1RA0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D D F [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19917_05 : ~halts (TM_from_str "1RB1LF_1RC---_1LD1RF_0LA0LE_---1LD_1RG1RD_0RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G C [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19917_06 : ~halts (TM_from_str "1RB1LF_1RC---_1LD1RF_0LA0LE_0RD1LD_1RG1RD_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_19917_07 : ~halts (TM_from_str "1RB1LF_1RC---_1LD1RF_0LA0LE_1RB1LD_1RG1RD_0RC0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F B [1] [1] [0;1] [1] [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_19917_08 : ~halts (TM_from_str "1RB1LF_1RC---_1LD1RF_0LE1LE_0LG0RF_0RG0LC_0RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E G C [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19917_09 : ~halts (TM_from_str "1RB1LF_1RC---_1RD1LC_1RE1RG_0LF1LC_1RA0LA_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C G D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19917_10 : ~halts (TM_from_str "1RB1LF_1RC---_1RD1LE_0RE1RA_1LF0RF_0LC0LG_0RC0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC---_1LD1RE_0LE1LA_1RF0LF_0RC0RG_0LC0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=11 *)
Lemma sbc7_19917_11 : ~halts (TM_from_str "1RB1LF_1RC---_1RD1LG_1RE0RD_1LF0RC_0LB0LC_1RG0LA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=1100 d1=1010 d1a=- *)
Lemma sbc7_19917_12 : ~halts (TM_from_str "1RB1LF_1RC0LA_0LD0RC_1RB1LE_---0LF_1LG0RA_1LB0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_1LC0RA_0RD0LC_1LB1RE_---0RF_1RG0LA_1RB0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [1] [0] [1;1;1] [0] [1;1;0;0] [1;0;1;0] [1;1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19917_13 : ~halts (TM_from_str "1RB1LF_1RC0LA_0RD0LF_1LE1RA_0RA---_0LB0RG_0RB0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19917_14 : ~halts (TM_from_str "1RB1LF_1RC0LA_0RD0LG_1LE1RA_0RA---_0LB0LE_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F B A [1] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.
