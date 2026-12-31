(* SBC7_16404.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 16404) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_16404_00 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA1LA_0RE0LA_1LF0RG_0LA1LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16404_01 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA1RB_0RE1LC_1LC---_0LA0LG_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LD_1RA1LB_0LE1RC_1RC---_0RA0RG_0LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16404_02 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA1RB_0RE1LC_1LC---_0LA0LG_0RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LD_1RA1LB_0LE1RC_1RC---_0RA0RG_0LF0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_16404_03 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LA1RB_0RE1LC_1LC---_0LA0LG_1RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LD_1RA1LB_0LE1RC_1RC---_0RA0RG_1LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat D F A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_16404_04 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LB1LA_0RE0LA_1LC0RG_0LA1LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=0001 d1=1101 d1a=11 *)
Lemma sbc7_16404_05 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LB1LA_0RE0LA_1LF0RG_0LA1LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F D G [1] [1] [0;1] [1] [0;0;0;1] [1;1;0;1] [0;1;0;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16404_06 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LD0RD_0LE0RF_1LA1LC_0LA0LG_0LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LD_1RD0LD_0RE0LF_1RA1RC_0RA0RG_0RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16404_07 : ~halts (TM_from_str "1RB1LF_0RC1RD_1LD1RG_0LE---_1LF0LB_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_16404_08 : ~halts (TM_from_str "1RB1LF_0RC1RE_0LD1RA_0RE0RG_1LF---_0LA0RG_0RB0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_16404_09 : ~halts (TM_from_str "1RB1LF_0RC1RE_1LD0LG_0LB---_0LA1RC_1LE0RC_0RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LE_1RD0RG_0RB---_0RA1LC_1RE0LC_0LA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_16404_10 : ~halts (TM_from_str "1RB1LF_0RC1RE_1LD1RB_0LB---_0LA1LC_1LG0RC_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LE_1RD1LB_0RB---_0RA1RC_1RG0LC_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G A [1] [1] [1;0] [1] [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_16404_11 : ~halts (TM_from_str "1RB1LF_0RC1RE_1LD1RB_0LB---_0LA1RC_1LE0LG_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LE_1RD1LB_0RB---_0RA1LC_1RE0RG_0LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E F [1] [0] [0;1] [0] [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16404_12 : ~halts (TM_from_str "1RB1LF_0RC1RE_1LD1RB_0RB---_0LA0LG_1LE0LD_0LA1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LE_1RD1LB_0LB---_0RA0RG_1RE0RD_0RA1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_16404_13 : ~halts (TM_from_str "1RB1LF_0RC1RE_1LD1RB_0RB---_0LA0LG_1LE0LD_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LE_1RD1LB_0LB---_0RA0RG_1RE0RD_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [0;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_16404_14 : ~halts (TM_from_str "1RB1LF_0RC1RE_1LD1RB_0RB---_0LA1LG_1LE0LD_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RF_0LC1LE_1RD1LB_0LB---_0RA1RG_1RE0RD_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.
