(* SBC7_14960.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14960) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=0100 d1a=- *)
Lemma sbc7_14960_00 : ~halts (TM_from_str "1RB0RF_0LB1RC_0RD0RE_0LE1LG_1LF---_0LG1RC_0RA1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F F C [1] [0] [0;1] [0] [0;1;1;0] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14960_01 : ~halts (TM_from_str "1RB0RF_0LB1RC_0RD0RG_1LE1RF_0LF1RA_1RB0LC_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14960_02 : ~halts (TM_from_str "1RB0RF_0LB1RC_0RD1LE_1LE1RA_0LA1RG_0LG---_0LC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_14960_03 : ~halts (TM_from_str "1RB0RF_0LB1RC_1LD1RG_1RF0LE_1LC1LD_1RB1RE_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A F [0] [1] [1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14960_04 : ~halts (TM_from_str "1RB0RF_0LC---_0LA1LD_1LE0RC_1RA0LG_1LG0RD_0LD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_0RA1RD_1RE0LC_1LA0RG_1RG0LD_0RD1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F D E [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14960_05 : ~halts (TM_from_str "1RB0RF_0LC---_0LD0LB_1RE1LF_1LE1RA_1LG0RG_0LD0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_0RD0RB_1LE1RF_1RE1LA_1RG0LG_0RD0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14960_06 : ~halts (TM_from_str "1RB0RF_0LC---_0LE1LD_0RE0RA_1RF0LF_0RG1RB_1LC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14960_07 : ~halts (TM_from_str "1RB0RF_0LC---_0LF1LD_0LE0RA_1RF0RB_0RG1RB_1LD1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14960_08 : ~halts (TM_from_str "1RB0RF_0LC---_0RA0LD_0RE0LF_1LF0RF_0LG1RC_1RD1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_0LA0RD_0LE0RF_1RF0LF_0RG1LC_1LD1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat E G F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14960_09 : ~halts (TM_from_str "1RB0RF_0LC---_0RD0LD_1LE1RF_0LF1RA_1RC0LG_0RB0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_14960_10 : ~halts (TM_from_str "1RB0RF_0LC---_0RD0LD_1LE1RF_0LF1RA_1RC0LG_0RD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14960_11 : ~halts (TM_from_str "1RB0RF_0LC---_0RD0RB_1LE0RG_1RA1RG_1LD1RC_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_14960_12 : ~halts (TM_from_str "1RB0RF_0LC---_0RF1RD_1LE0LC_1RA0LD_1RG0RB_1RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D G F [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_14960_13 : ~halts (TM_from_str "1RB0RF_0LC---_0RF1RD_1LE0LC_1RA0LD_1RG0RF_1RE1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F C [1] [0] [0;1] [0] [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_14960_14 : ~halts (TM_from_str "1RB0RF_0LC---_1LE0RD_1RC0RG_1LF1LC_0LA0LB_1RB1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LF_0RC---_1RE0LD_1LC0LG_1RF1RC_0RA0RB_1LB1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C B C [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.
