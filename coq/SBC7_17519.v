(* SBC7_17519.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17519) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_17519_00 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RB_0LA1LE_1LC1LF_1LG0LG_0LA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LB_0RA1RE_1RC1RF_1RG0RG_0RA0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F E [1] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17519_01 : ~halts (TM_from_str "1RB---_1RC1RB_1LD0RD_1LA0LE_0RA1LF_1LC0LG_0RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LB_1RD0LD_1RA0RE_0LA1RF_1RC0RG_0LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B F E [1] [1] [1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17519_02 : ~halts (TM_from_str "1RB---_1RC1RD_1LB0RA_1LE1RD_1LG1LF_0LC0LE_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC1LD_1RB0LA_1RE1LD_1RG1RF_0RC0RE_0RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17519_03 : ~halts (TM_from_str "1RB0LA_0LB0RC_0RD0LE_1LE1RC_0LF1RF_1LA1LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RB0LC_0LD0RE_1RE1LC_0RF1LF_1RA1RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=001101 d1a=001 *)
Lemma sbc7_17519_04 : ~halts (TM_from_str "1RB0LA_0LC0LD_1LD1LB_0RE0LF_0RB1RF_1RG---_1LA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0RD_1RD1RB_0LE0RF_0LB1LF_1LG---_1RA0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat E B A [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [0;0;1;1;0;1] [1;1;0;1;1;0] [0;0;1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17519_05 : ~halts (TM_from_str "1RB0LA_0LC0RF_1LE1LD_1LB0LF_0RB---_1RG1RB_1LA1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC0LF_1RE1RD_1RB0RF_0LB---_1LG1LB_1RA1RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G A F [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17519_06 : ~halts (TM_from_str "1RB0LA_0LC1LG_1LE0RD_1RC0RA_1LF1LC_1RC0LB_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0RC1RG_1RE0LD_1LC0LA_1RF1RC_1LC0RB_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17519_07 : ~halts (TM_from_str "1RB0LA_0RC---_0RD0RA_1LD1LE_0LF0LB_0LG0LD_1RB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC---_0LD0LA_1RD1RE_0RF0RB_0RG0RD_1LB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C D F [0] [1] [1;0] [1] [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17519_08 : ~halts (TM_from_str "1RB0LA_0RC0LB_0LD1RG_1LE0LA_1RD1LF_1LB0LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RB_0RD1LG_1RE0RA_1LD1RF_1RB0RA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_17519_09 : ~halts (TM_from_str "1RB0LA_0RC0LB_0LD1RG_1RC1LE_1RA1LF_1LB0LA_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0RB_0RD1LG_1LC1RE_1LA1RF_1RB0RA_---0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_17519_10 : ~halts (TM_from_str "1RB0LA_0RC0RB_1LD0RG_1LE---_0LF0LB_1LB0LC_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_0LC0LB_1RD0LG_1RE---_0RF0RB_1RB0RC_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [1;0;0] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_17519_11 : ~halts (TM_from_str "1RB0LA_1LB0LC_0RD1LG_1RE---_0RB1RF_0LC1LA_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RB0RC_0LD1RG_1LE---_0LB1LF_0RC1RA_1RE0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat E A G [1] [0] [0;1] [0] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_17519_12 : ~halts (TM_from_str "1RB0LA_1LC---_0LG0LD_1RE0RB_1RF0RD_1LA1RG_1RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_0RG0RD_1LE0LB_1LF0LD_1RA1LG_1LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F A G [1] [0] [1;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [1;0;1;1;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_17519_13 : ~halts (TM_from_str "1RB0LA_1LC---_1RF0LD_1LE1RG_1LC0LB_0LA0RD_0LG0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC---_1LF0RD_1RE1LG_1RC0RB_0RA0LD_0RG0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G B D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17519_14 : ~halts (TM_from_str "1RB0LA_1LC0RA_0RA0LD_1LE0RE_1RF0LG_---1LG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RA_1RC0LA_0LA0RD_1RE0LE_1LF0RG_---1RG_0RC1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
