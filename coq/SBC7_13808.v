(* SBC7_13808.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13808) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13808_00 : ~halts (TM_from_str "1RB0LE_0LB1RC_0RD---_1LE0LF_0LF0LA_0RA1LG_1RG1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RB1LC_0LD---_1RE0RF_0RF0RA_0LA1RG_1LG1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_13808_01 : ~halts (TM_from_str "1RB0LE_0LB1RC_0RD0RG_1LD1RA_1LC1LF_0LE1LB_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=01 *)
Lemma sbc7_13808_02 : ~halts (TM_from_str "1RB0LE_0LB1RC_0RD0RG_1LD1RA_1RE1LF_0LE1LB_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=- *)
Lemma sbc7_13808_03 : ~halts (TM_from_str "1RB0LE_0LB1RC_0RD1RG_1LD1RA_1LC1LF_0LE1LC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_13808_04 : ~halts (TM_from_str "1RB0LE_0LB1RC_0RD1RG_1LD1RA_1RC1LF_0LE1LC_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [1] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13808_05 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD---_1LA0RA_1LA0LF_0LG1RG_0RC1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13808_06 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD---_1LA0RA_1LA1LF_1LG0RB_0RA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0111 d1=0110 d1a=- *)
Lemma sbc7_13808_07 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD---_1LA0RA_1LA1LF_1LG0RB_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G B D [1] [1] [1;0] [1] [0;1;1;1] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=1 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_13808_08 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD---_1LA1RF_0LG1LA_0RG0LG_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E D G [0] [1] [1;0] [1] [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13808_09 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD1LG_1LA0RA_1LA1RF_1LE0RC_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_13808_10 : ~halts (TM_from_str "1RB0LE_0LB1RC_1RD1LG_1LA1LE_1LA1RF_0RC0RA_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B D [0] [1] [1;0] [1] [0;1;1;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13808_11 : ~halts (TM_from_str "1RB0LE_0LC---_0LA0RD_1LE1RG_0LF---_1RG1LC_0RD1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_0RA0LD_1RE1LG_0RF---_1LG1RC_0LD1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13808_12 : ~halts (TM_from_str "1RB0LE_0LC---_0LA1RD_0RE1LA_1LF0RC_0LG0LD_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_0RA1LD_0LE1RA_1RF0LC_0RG0RD_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_13808_13 : ~halts (TM_from_str "1RB0LE_0LC---_0LA1RD_0RE1LA_1LF0RC_0LG0LD_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_0RA1LD_0LE1RA_1RF0LC_0RG0RD_1LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E G F [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13808_14 : ~halts (TM_from_str "1RB0LE_0LC---_0LD0LB_1RE1LG_0RF1LA_0RG1RE_1LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_0RC---_0RD0RB_1LE1RG_0LF1RA_0LG1LE_1RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.
