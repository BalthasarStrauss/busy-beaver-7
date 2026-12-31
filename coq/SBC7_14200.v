(* SBC7_14200.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14200) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14200_00 : ~halts (TM_from_str "1RB0LF_1LC---_1LE1RD_1LA0RE_1RD0RA_1LG1LC_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_1RE1LD_1RA0LE_1LD0LA_1RG1RC_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E G A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14200_01 : ~halts (TM_from_str "1RB0LF_1LC---_1LF0RD_0RE0LD_1LC1RG_1RA1RD_0RC1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E C [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14200_02 : ~halts (TM_from_str "1RB0LF_1LC---_1RA1RD_1LA0RE_1RD0RB_1LG0RA_0LA0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC---_1LA1LD_1RA0LE_1LD0LB_1RG0LA_0RA0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G A [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14200_03 : ~halts (TM_from_str "1RB0LF_1LC---_1RE0LD_1RC1LG_0LD1RF_0RG1RB_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E F [0] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_14200_04 : ~halts (TM_from_str "1RB0LF_1LC---_1RE0LD_1RC1LG_1RA1RF_0RG1RB_0LA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F E F [0] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14200_05 : ~halts (TM_from_str "1RB0LF_1LC0LA_0RA1RD_---0RE_1LF0RF_0LG0LC_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RA_0LA1LD_---0LE_1RF0LF_0RG0RC_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14200_06 : ~halts (TM_from_str "1RB0LF_1LC0LA_0RG1RD_---0RE_1LF0RF_0LG0LC_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RA_0LG1LD_---0LE_1RF0LF_0RG0RC_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_14200_07 : ~halts (TM_from_str "1RB0LF_1LC0LB_0LF1RD_1LB0RE_1LC0RA_1RB0LG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RB_0RF1LD_1RB0LE_1RC0LA_1LB0RG_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C D [0] [1] [0;1;0] [1] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_14200_08 : ~halts (TM_from_str "1RB0LF_1LC0LB_0RD1LA_1LB0LE_1RF0RC_0RG---_0RC1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RB_0LD1RA_1RB0RE_1LF0LC_0LG---_0LC1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A B [1] [1] [0;1] [1] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14200_09 : ~halts (TM_from_str "1RB0LF_1LC0LC_0LA0RD_1RG1RE_1LA1RB_1LB0RG_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RC_0RA0LD_1LG1LE_1RA1LB_1RB0LG_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14200_10 : ~halts (TM_from_str "1RB0LF_1LC0LC_0LA0RD_1RG1RE_1LA1RB_1LB1LB_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0RC_0RA0LD_1LG1LE_1RA1LB_1RB1RB_0RF---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14200_11 : ~halts (TM_from_str "1RB0LF_1LC0LC_0LA1RD_0RF0RE_1LC1RA_0RE0RG_0LB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14200_12 : ~halts (TM_from_str "1RB0LF_1LC0LC_0LA1RD_0RF0RE_1LC1RA_0RE0RG_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A F [0] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14200_13 : ~halts (TM_from_str "1RB0LF_1LC0LC_1RA1RD_0RG1RE_1LA---_1LA0LD_1RC0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A G D [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14200_14 : ~halts (TM_from_str "1RB0LF_1LC0LC_1RD0LB_0LA0RE_1RF0LD_0RD0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
