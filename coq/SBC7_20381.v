(* SBC7_20381.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20381) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_20381_00 : ~halts (TM_from_str "1RB1RG_1LC---_0RE0LD_1LB1LF_0LA0RF_0LG1RC_1RC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_0LE0RD_1RB1RF_0RA0LF_0RG1LC_1LC1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F F E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_20381_01 : ~halts (TM_from_str "1RB1RG_1LC---_0RF1RD_1LF0LE_0LE1LD_1RA0RE_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F A G [1] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20381_02 : ~halts (TM_from_str "1RB1RG_1LC---_1LD1RC_0RA1LE_1LF0LF_1LG1LE_1LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1RD1LC_0LA1RE_1RF0RF_1RG1RE_1RC0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20381_03 : ~halts (TM_from_str "1RB1RG_1LC---_1LE0RD_1RE0LC_1LF0LF_0LD0RA_1LD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1RE0LD_1LE0RC_1RF0RF_0RD0LA_1RD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G C F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20381_04 : ~halts (TM_from_str "1RB1RG_1LC---_1LF0LD_0LE0RB_1RC0LB_1LD0RA_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1RF0RD_0RE0LB_1LC0RB_1RD0LA_1RE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20381_05 : ~halts (TM_from_str "1RB1RG_1LC---_1RA1LD_0RE1LD_0RC0LF_1LC0RG_1RF1RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20381_06 : ~halts (TM_from_str "1RB1RG_1LC---_1RE0LD_1LC1LF_1LF0RE_0RA0LD_1RF0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20381_07 : ~halts (TM_from_str "1RB1RG_1LC---_1RE0LD_1LC1LF_1LF0RE_0RA0LD_1RF0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20381_08 : ~halts (TM_from_str "1RB1RG_1LC---_1RE0LD_1LC1RB_1LC1RF_1RG0RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20381_09 : ~halts (TM_from_str "1RB1RG_1LC---_1RE0LD_1LC1RD_1LC1RF_1RG0RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20381_10 : ~halts (TM_from_str "1RB1RG_1LC---_1RE0LD_1LC1RE_1LC1RF_1RG0RA_0RC0RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_20381_11 : ~halts (TM_from_str "1RB1RG_1LC---_1RE0LD_1LE1RG_1RF1LC_1RA0RF_0RC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat D A F [0] [1] [1;1;0] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1100 d1a=- *)
Lemma sbc7_20381_12 : ~halts (TM_from_str "1RB1RG_1LC---_1RF0LD_1LE0RC_0LC1LB_0RA0LC_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1LF0RD_1RE0LC_0RC1RB_0LA0RC_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1100 d1a=- *)
Lemma sbc7_20381_13 : ~halts (TM_from_str "1RB1RG_1LC---_1RF0LD_1LE0RC_0LC1LB_0RA0LC_0LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1LF0RD_1RE0LC_0RC1RB_0LA0RC_0RD1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1100 d1a=- *)
Lemma sbc7_20381_14 : ~halts (TM_from_str "1RB1RG_1LC---_1RF0LD_1LE1LF_0LC1LB_0RA0LC_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LG_1RC---_1LF0RD_1RE1RF_0RC1RB_0LA0RC_0RG0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C E [0] [1] [1;0] [1] [1;1;0;1] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.
