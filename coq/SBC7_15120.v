(* SBC7_15120.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 15120) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_15120_00 : ~halts (TM_from_str "1RB0RG_0RC0LB_0LD0RA_1RE1LD_1RC0LF_---0LA_1LE1RF") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D A F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=110101 d1=110110 d1a=1 *)
Lemma sbc7_15120_01 : ~halts (TM_from_str "1RB0RG_0RC0LB_1LD0RA_1LE---_0LF0LD_1RB1LC_0LA0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RB_1RD0LA_1RE---_0RF0RD_1LB1RC_0RA0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C E F [0] [1] [1;0;0] [1] [1;1;0;1;0;1] [1;1;0;1;1;0] [1;0;0;1;0;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15120_02 : ~halts (TM_from_str "1RB0RG_0RC0LB_1LD1RA_1LE0RC_0LF1RB_1LG---_1RA0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [0] [1] [1;1] [1] [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=0 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_15120_03 : ~halts (TM_from_str "1RB0RG_0RC0LB_1LD1RE_0LE---_1RF1LA_0RA0LG_1RB0RD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E A C [0] [0] [1;0;0] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1;0;0;1;0;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_15120_04 : ~halts (TM_from_str "1RB0RG_0RC0LB_1RD---_1LE0RE_1RG0LF_0LA0RB_1LA0LF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E C [0] [0] [0;1] [0] [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_15120_05 : ~halts (TM_from_str "1RB0RG_0RC0LC_0LD1RA_0RE1LD_1LF1RF_0LA0RA_0LC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B A [0] [1] [0;1] [1] [1;1;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_15120_06 : ~halts (TM_from_str "1RB0RG_0RC0LC_0LD1RF_1LE0RA_0LA1LE_0RG1RB_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RC_0RD1LF_1RE0LA_0RA1RE_0LG1LB_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A E [0] [0] [1;0] [0] [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15120_07 : ~halts (TM_from_str "1RB0RG_0RC0LC_0RD0LE_1LE1LF_0LF1LF_0LA0RA_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LG_0LC0RC_0LD0RE_1RE1RF_0RF1RF_0RA0LA_1RD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C A F [0] [0] [1;0] [0] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15120_08 : ~halts (TM_from_str "1RB0RG_0RC0LC_0RD0RB_1LE1RA_0LF1RE_0LA0LB_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=101 *)
Lemma sbc7_15120_09 : ~halts (TM_from_str "1RB0RG_0RC0LC_1LD0RF_0LE1RA_1LF0LB_1RA1RA_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B A B [0] [1] [0;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [0;1;0;0;1;0] [1;0;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_15120_10 : ~halts (TM_from_str "1RB0RG_0RC0LC_1LD1RF_0LE0RB_1RB1RC_0RD1RG_0LA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_15120_11 : ~halts (TM_from_str "1RB0RG_0RC0LD_0LD0RG_1LE0RB_1RA1LF_0RB1RD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15120_12 : ~halts (TM_from_str "1RB0RG_0RC0LD_0RD0RB_1LE1RA_0LF0RB_0LA0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15120_13 : ~halts (TM_from_str "1RB0RG_0RC0LD_0RD0RB_1LE1RA_0LF0RB_0LA1LD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_15120_14 : ~halts (TM_from_str "1RB0RG_0RC0LD_0RD0RB_1LE1RA_0LF0RB_0LA1RD_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.
