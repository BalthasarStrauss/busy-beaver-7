(* SBC7_13416.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13416) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13416_00 : ~halts (TM_from_str "1RB0LC_0RC---_1LD0RF_0LE0LG_0RF1LC_0LA1RG_0RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC---_1RD0LF_0RE0RG_0LF1RC_0RA1LG_0LC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13416_01 : ~halts (TM_from_str "1RB0LC_0RC---_1LD0RF_0LE0LG_1RB1LC_0LA1RG_0RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC---_1RD0LF_0RE0RG_1LB1RC_0RA1LG_0LC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13416_02 : ~halts (TM_from_str "1RB0LC_0RC---_1LD0RF_0LE0LG_1RB1LC_0LE1RG_0RC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC---_1RD0LF_0RE0RG_1LB1RC_0RE1LG_0LC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_13416_03 : ~halts (TM_from_str "1RB0LC_0RC---_1LD0RF_1LE1LB_0LA0LD_1RG1LB_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC---_1RD0LF_1RE1RB_0RA0RD_1LG1RB_0LD0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F E D [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=001011 d1=001111 d1a=- *)
Lemma sbc7_13416_04 : ~halts (TM_from_str "1RB0LC_0RC---_1LD0RF_1LE1RA_0LA0LD_0RG1RC_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC---_1RD0LF_1RE1LA_0RA0RD_0LG1LC_0RA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C D E [1] [1] [0;1;0] [1] [0;0;1;0;1;1] [0;0;1;1;1;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13416_05 : ~halts (TM_from_str "1RB0LC_0RC---_1LD0RG_0LE0LB_1RF1LC_0LC1LA_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC---_1RD0LG_0RE0RB_1LF1RC_0RC1RA_0RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13416_06 : ~halts (TM_from_str "1RB0LC_0RC---_1LD0RG_0LE0LB_1RF1LC_0RC1LA_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC---_1RD0LG_0RE0RB_1LF1RC_0LC1RA_0RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13416_07 : ~halts (TM_from_str "1RB0LC_0RC---_1LD0RG_0LE0LF_1RF1LC_0RC1LA_0LA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC---_1RD0LG_0RE0RF_1LF1RC_0LC1RA_0RA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13416_08 : ~halts (TM_from_str "1RB0LC_0RC---_1LD0RG_0LE0LF_1RF1LC_0RC1LA_0LE1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_0LC---_1RD0LG_0RE0RF_1LF1RC_0LC1RA_0RE1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13416_09 : ~halts (TM_from_str "1RB0LC_0RC---_1LD1LC_0LE0RC_1RE1RF_0RA0RG_1RF0RE") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13416_10 : ~halts (TM_from_str "1RB0LC_0RC---_1LD1LG_0LE1LD_1RB1RF_0RA0RG_1RE0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13416_11 : ~halts (TM_from_str "1RB0LC_0RC---_1LD1RE_0LE0RA_0RF1RC_0LG0RB_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13416_12 : ~halts (TM_from_str "1RB0LC_0RC---_1LD1RE_0LE0RA_0RF1RC_1LG0RB_1RG0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13416_13 : ~halts (TM_from_str "1RB0LC_0RC---_1LD1RE_0LE0RA_0RF1RF_0LG0RB_1RB1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13416_14 : ~halts (TM_from_str "1RB0LC_0RC---_1LD1RE_0LE0RA_0RG0RF_0LC---_0LA0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.
