(* SBC7_13809.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13809) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13809_00 : ~halts (TM_from_str "1RB0LE_0LC---_0LD1LC_1RD1RE_0RF0RG_1LF0LA_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13809_01 : ~halts (TM_from_str "1RB0LE_0LC---_0LD1LC_1RD1RE_0RF0RG_1RA0LA_1RE0LC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13809_02 : ~halts (TM_from_str "1RB0LE_0LC---_0LD1LC_1RD1RE_0RF0RG_1RA0LA_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13809_03 : ~halts (TM_from_str "1RB0LE_0LC---_0LD1LC_1RD1RE_1RF0RG_0LG0LC_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13809_04 : ~halts (TM_from_str "1RB0LE_0LC---_0LD1LC_1RD1RE_1RF0RG_1LE0LC_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_13809_05 : ~halts (TM_from_str "1RB0LE_0LC---_0LD1LC_1RD1RE_1RF0RG_1RB0LC_1RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C E A [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_13809_06 : ~halts (TM_from_str "1RB0LE_0LC---_0LD1LC_1RE1RF_0RF0RD_0LA1RG_1LG1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_0RD1RC_1LE1LF_0LF0LD_0RA1LG_1RG1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_13809_07 : ~halts (TM_from_str "1RB0LE_0LC---_0LD1LC_1RE1RF_0RF0RD_0LA1RG_1RC1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_0RD1RC_1LE1LF_0LF0LD_0RA1LG_1LC1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_13809_08 : ~halts (TM_from_str "1RB0LE_0LC---_0LD1LC_1RE1RF_0RF0RD_0LA1RG_1RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_0RD1RC_1LE1LF_0LF0LD_0RA1LG_1LF1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13809_09 : ~halts (TM_from_str "1RB0LE_0LC---_0LF0LD_0RE1LA_1LC0RG_1RD1LE_0LF1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_0RF0RD_0LE1RA_1RC0LG_1LD1RE_0RF1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13809_10 : ~halts (TM_from_str "1RB0LE_0LC---_0LF0RD_0RE0RB_1LF1RG_0LG0RA_1RD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_13809_11 : ~halts (TM_from_str "1RB0LE_0LC---_0LF1LD_1RA0RE_1RG1LB_1RF1RG_0RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C D G [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13809_12 : ~halts (TM_from_str "1RB0LE_0LC---_0LG1RD_0RE1LA_1LF0RC_0LG0LD_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_0RG1LD_0LE1RA_1RF0LC_0RG0RD_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0111 d1=0101 d1a=01 *)
Lemma sbc7_13809_13 : ~halts (TM_from_str "1RB0LE_0LC---_0LG1RD_0RE1LA_1LF0RC_0LG0LD_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_0RG1LD_0LE1RA_1RF0LC_0RG0RD_1LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat C E D [0] [1] [0;1] [1] [0;1;1;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13809_14 : ~halts (TM_from_str "1RB0LE_0LC---_0RD0RB_1LE0RE_0LF1LC_1RC1LG_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_0LD0LB_1RE0LE_0RF1RC_1LC1RG_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
