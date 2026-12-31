(* SBC7_13212.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 13212) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_13212_00 : ~halts (TM_from_str "1RB0LB_0LC0RF_---1LD_0LE0LA_1LA1LG_1RE0LF_0RF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LF_---1RD_0RE0RA_1RA1RG_1LE0RF_0LF1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat E B A [1] [0] [0;1;1] [0] [0;1;0;1;0;0] [1;1;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_13212_01 : ~halts (TM_from_str "1RB0LB_0LC0RF_1LF1LD_1LE---_1LA1LB_1RG1RG_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LF_1RF1RD_1RE---_1RA1RB_1LG1LG_0LA1RB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat A C E [0] [0] [1;0] [0] [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13212_02 : ~halts (TM_from_str "1RB0LB_0LC0RF_1RE0RD_1LB1RB_1LE1LA_1RG1RC_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LF_1LE0LD_1RB1LB_1RE1RA_1LG1LC_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13212_03 : ~halts (TM_from_str "1RB0LB_0LC0RG_0RD1RD_0RE0RD_1LF1RA_0LA1LC_0LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B A G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_13212_04 : ~halts (TM_from_str "1RB0LB_0LC0RG_1RE0RD_1LB1RB_1LF1LA_---1LA_0RF1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC0LG_1LE0LD_1RB1LB_1RF1RA_---1RA_0LF1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B B C [1] [0] [0;1] [0] [1;1;1;0] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_13212_05 : ~halts (TM_from_str "1RB0LB_0LC1LA_1LE0LD_1LE---_1LF0RG_0RE1RA_1LC1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RA_1RE0RD_1RE---_1RF0LG_0LE1LA_1RC1LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat G E B [0] [1] [0;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000010 d1=010010 d1a=01 *)
Lemma sbc7_13212_06 : ~halts (TM_from_str "1RB0LB_0LC1LD_1LD0RD_1RE0LF_1LA0RA_0LG---_0LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RD_1RD0LD_1LE0RF_1RA0LA_0RG---_0RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B C G [1] [0] [0;1;0] [0] [0;0;0;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [0;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_13212_07 : ~halts (TM_from_str "1RB0LB_0LC1LD_1RE1RD_0LB1RA_0RF---_0RG0RE_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C F E [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13212_08 : ~halts (TM_from_str "1RB0LB_0LC1LF_0RD1RD_0RE---_1LF1RG_0LA0RB_0RF1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G B [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13212_09 : ~halts (TM_from_str "1RB0LB_0LC1LF_0RD1RD_0RE---_1LF1RG_0LA0RD_0RF1RB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B G D [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13212_10 : ~halts (TM_from_str "1RB0LB_0LC1LF_1RE1LD_1LB0RB_0RD0LA_0RG---_0RC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1RF_1LE1RD_1RB0LB_0LD0RA_0LG---_0LC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13212_11 : ~halts (TM_from_str "1RB0LB_0LC1RE_0RF0LD_1LA---_0LF1LA_1RG0RB_1LC1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LE_0LF0RD_1RA---_0RF1RA_1LG0LB_1RC1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_13212_12 : ~halts (TM_from_str "1RB0LB_0LC1RE_0RG0LD_1LA---_1LF1LA_0LD0RG_1LC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LE_0LG0RD_1RA---_1RF1RA_0RD0LG_1RC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E A C [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_13212_13 : ~halts (TM_from_str "1RB0LB_0LC1RE_1RG0LD_1LA---_1LF1LA_0LD0RG_1LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LE_1LG0RD_1RA---_1RF1RA_0RD0LG_1RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D B [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=110100 d1=100100 d1a=1 *)
Lemma sbc7_13212_14 : ~halts (TM_from_str "1RB0LB_0LC1RF_0RD1LD_1RE0LF_1LC0RB_1LA0LG_---1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RB_0RC1LF_0LD1RD_1LE0RF_1RC0LB_1RA0RG_---1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F B F [1] [0] [0;1;1] [0] [1;1;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.
