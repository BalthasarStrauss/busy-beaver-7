(* SBC7_19083.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 19083) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19083_00 : ~halts (TM_from_str "1RB0RF_0LC1RG_1LE1LD_0LE0RA_1RF0LE_0RB1LA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19083_01 : ~halts (TM_from_str "1RB0RF_0LC1RG_1LE1LD_0RE0RA_1RF0LE_0RB1LA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19083_02 : ~halts (TM_from_str "1RB0RF_0LC1RG_1LE1LD_1RE0RA_1RF0LE_0RB1LA_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=0110 d1=1010 d1a=- *)
Lemma sbc7_19083_03 : ~halts (TM_from_str "1RB0RF_0LC1RG_1RA1RD_0LE---_1LF1RE_0LG0LE_0RA0RC") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat F F G [1] [0] [0;1] [0] [0;1;1;0] [1;0;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_19083_04 : ~halts (TM_from_str "1RB0RF_0LC1RG_1RD0RB_1LE1RB_1RA0LD_1LA---_0RE0RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D G B [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19083_05 : ~halts (TM_from_str "1RB0RF_0LC1RG_1RD1LB_0RE1LA_1LF1RC_0LC0RD_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19083_06 : ~halts (TM_from_str "1RB0RF_0LC1RG_1RD1LB_0RE1LA_1LF1RC_0RC0RD_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_19083_07 : ~halts (TM_from_str "1RB0RF_0RC---_0LC0LD_1RE1LD_1RF1LC_1RC1RG_0RF0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A G [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_19083_08 : ~halts (TM_from_str "1RB0RF_0RC---_0LD---_1LE1RG_0LG0RA_0RD0RC_1RF0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_19083_09 : ~halts (TM_from_str "1RB0RF_0RC---_0LD1RG_1LE1LB_0LF1LE_0RG0LD_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_0RD1LG_1RE1RB_0RF1RE_0LG0RD_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F E [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_19083_10 : ~halts (TM_from_str "1RB0RF_0RC---_0RD1RF_0LE0RC_1RF1LE_1LG1RA_1RD0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E A F [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_19083_11 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0RA_0RE1LC_1LF1RD_0LG0LF_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_1RD0LA_0LE1RC_1RF1LD_0RG0RF_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E F [1] [1] [0;1] [1] [0;0;1;1] [0;1;1;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_19083_12 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0RA_1LE0LB_1LF0RD_0LG1LF_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_1RD0LA_1RE0RB_1RF0LD_0RG1RF_1LB0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F E [0] [1] [0;1] [1] [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_19083_13 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0RA_1LE0RD_0LF0LB_1LG0LC_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_1RD0LA_1RE0LD_0RF0RB_1RG0RC_1LA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_19083_14 : ~halts (TM_from_str "1RB0RF_0RC---_1LD0RA_1LE0RD_0LF1LD_1LG0LC_1RA1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0LC---_1RD0LA_1RE0LD_0RF1RD_1RG0RC_1LA1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat A D E [0] [1] [0;1;0] [1] [0;0;1;1;1;1] [0;0;1;1;0;1] [0;1;0;0;1;0] (@nil Sym) [1;1;1;1] 15000%N. Qed.
