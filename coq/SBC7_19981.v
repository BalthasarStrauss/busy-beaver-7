(* SBC7_19981.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19981) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19981_00 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RE0LD_1LC1RE_0LF0RA_1RA0LD_---0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19981_01 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RE0LD_1LC1RG_---0RA_1RA0LB_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_19981_02 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RE0LD_1LC1RG_---0RA_1RA0LD_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19981_03 : ~halts (TM_from_str "1RB1LG_1LC0RF_1RE0LD_1LC1RG_---0RA_1RA1RG_0LC0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19981_04 : ~halts (TM_from_str "1RB1LG_1LC0RG_0LA1RD_0RB0LE_0LD1RF_0LC---_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LG_0RA1LD_0LB0RE_0RD1LF_0RC---_1RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=011011 d1a=- *)
Lemma sbc7_19981_05 : ~halts (TM_from_str "1RB1LG_1LC0RG_0LA1RD_0RB0LE_0LD1RF_0RB---_1LE0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LG_0RA1LD_0LB0RE_0RD1LF_0LB---_1RE0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E G [0] [0] [0;0;1] [0] [0;1;1;0;1;0] [0;1;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_19981_06 : ~halts (TM_from_str "1RB1LG_1LC0RG_1LE0LD_0LC---_0LF0LA_0RA0RE_1RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LG_1RE0RD_0RC---_0RF0RA_0LA0LE_1LE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E C [0] [1] [1;0;0] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [1;0;0;1;0;0] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19981_07 : ~halts (TM_from_str "1RB1LG_1LC0RG_1LE0LD_0LC---_1LF0LF_1RB0RA_1RE0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC0LG_1RE0RD_0RC---_1RF0RF_1LB0LA_1LE0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D F [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19981_08 : ~halts (TM_from_str "1RB1LG_1LC0RG_1RD0LC_0LE0RF_0LB1LC_1RB---_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19981_09 : ~halts (TM_from_str "1RB1LG_1LC0RG_1RD0LC_0LE0RF_0LC1LC_1RB---_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C F G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_19981_10 : ~halts (TM_from_str "1RB1LG_1LC1LA_0RF0RD_0RC0RE_0LB0LG_1LG1RD_0LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RA_0LF0LD_0LC0LE_0RB0RG_1RG1LD_0RE---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E G [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19981_11 : ~halts (TM_from_str "1RB1LG_1LC1LA_1LE0LD_0LE---_1RF0LB_1LE0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RA_1RE0RD_0RE---_1LF0RB_1RE0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F B D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_19981_12 : ~halts (TM_from_str "1RB1LG_1LC1LA_1RE1LD_1RE0LF_1LB0RF_0LA0RC_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RA_1LE1RD_1LE0RF_1RB0LF_0RA0LC_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C G F [0] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19981_13 : ~halts (TM_from_str "1RB1LG_1LC1LC_0RG0LD_1RE0LA_0RF---_1LA1RC_0LD0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=011111 d1=111111 d1a=11 *)
Lemma sbc7_19981_14 : ~halts (TM_from_str "1RB1LG_1LC1LD_1LA0LB_1RG0RE_1LB1RF_---0RD_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_1RC1RD_1RA0RB_1LG0LE_1RB1LF_---0LD_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E C B [0] [1] [0;1;0] [1] [0;1;1;1;1;1] [1;1;1;1;1;1] [0;1;0;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.
