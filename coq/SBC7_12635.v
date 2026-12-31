(* SBC7_12635.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12635) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12635_00 : ~halts (TM_from_str "1RB1RC_0LA0LG_0RD---_1LE1LA_0LF0RB_1RB1LD_0LE0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0RG_0LD---_1RE1RA_0RF0LB_1LB1RD_0RE0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1111 d1a=1111 *)
Lemma sbc7_12635_01 : ~halts (TM_from_str "1RB1RC_0LA0RB_0RD---_1LE0RA_0LF0RD_0LG0LE_1RG1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;1] [1;0;1;0] [1;1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=1001 d1a=- *)
Lemma sbc7_12635_02 : ~halts (TM_from_str "1RB1RC_0LA0RB_1RD---_0LE0RA_0RG1RF_1LG0LD_1RD0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [1] [1;0] [1] [1;1;0;1] [1;0;0;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12635_03 : ~halts (TM_from_str "1RB1RC_0LA0RC_0RD0LC_1LE1RG_0LF---_1RB0LC_0RB1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12635_04 : ~halts (TM_from_str "1RB1RC_0LA0RC_0RD1RG_1LE1RF_0LF---_0RB0LC_0LG1LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12635_05 : ~halts (TM_from_str "1RB1RC_0LA0RF_1RD0LE_1LC0RA_1LC1LE_0RD0RG_0RE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=0101 d1a=- *)
Lemma sbc7_12635_06 : ~halts (TM_from_str "1RB1RC_0LA0RF_1RD0LE_1LC0RA_1LF1LD_0RD0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [0] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12635_07 : ~halts (TM_from_str "1RB1RC_0LA0RG_1LD---_0LF0LE_0RC0LB_1RA0RC_1RA1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F B G [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_12635_08 : ~halts (TM_from_str "1RB1RC_0LC1LC_1RF0LD_0RE0LG_1LB---_0RA0RG_0RA1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=1101 d1a=1101 *)
Lemma sbc7_12635_09 : ~halts (TM_from_str "1RB1RC_0LC1LD_1RD1LB_0RE1LG_---1RF_1RG0LC_0RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G C [1] [0] [0;1] [0] [0;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12635_10 : ~halts (TM_from_str "1RB1RC_0RC0LD_1LD1LA_0LA0RE_1RB0LF_1LG---_0LB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC0RD_1RD1RA_0RA0LE_1LB0RF_1RG---_0RB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12635_11 : ~halts (TM_from_str "1RB1RC_0RC0RA_0RD0LC_1LE0RF_1LA---_0RA1RG_0LG1LE") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat A A D [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12635_12 : ~halts (TM_from_str "1RB1RC_0RC1LF_0LD1RA_0RE0LD_1LF0RG_0LA0RE_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_12635_13 : ~halts (TM_from_str "1RB1RC_0RC1RF_1LD1LF_0LA1LE_1LA---_1LB0LG_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0LC1LF_1RD1RF_0RA1RE_1RA---_1RB0RG_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B E G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12635_14 : ~halts (TM_from_str "1RB1RC_1LA0RD_0RD0LC_1LE1RF_1LA0RC_0RE0RG_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A D E [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.
