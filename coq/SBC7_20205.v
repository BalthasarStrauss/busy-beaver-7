(* SBC7_20205.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20205) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20205_00 : ~halts (TM_from_str "1RB1RE_0LC1LC_0RA1LD_0LE0RG_1RC0RF_0LB---_0RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C B [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20205_01 : ~halts (TM_from_str "1RB1RE_0LC1LC_0RA1LD_0LE0RG_1RC0RF_0LG---_0LC0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E C A [0] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20205_02 : ~halts (TM_from_str "1RB1RE_0LC1LC_0RA1LD_0LE1LA_1RC0RF_0LB0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20205_03 : ~halts (TM_from_str "1RB1RE_0LC1LC_0RA1LD_0LE1LB_1RC0RF_0LB0RG_0RA---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_20205_04 : ~halts (TM_from_str "1RB1RE_0LC1LD_1LF0LD_0RE0RG_1LC0RA_1RE1LB_---1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RD_1RF0RD_0LE0LG_1RC0LA_1LE1RB_---1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_20205_05 : ~halts (TM_from_str "1RB1RE_0LC1LE_0RD0LC_1LE0RA_1LF0RG_1RE1LA_---1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F D B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20205_06 : ~halts (TM_from_str "1RB1RE_0LC1LF_1RE1LD_1LB0RB_0RD0LF_0RA0LG_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RF_1LE1RD_1RB0LB_0LD0RF_0LA0RG_0RC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20205_07 : ~halts (TM_from_str "1RB1RE_0LC1LF_1RE1LD_1LB0RB_0RD0LG_0RA---_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RF_1LE1RD_1RB0LB_0LD0RG_0LA---_0RC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D C B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=1 d0=001011 d1=011011 d1a=01 *)
Lemma sbc7_20205_08 : ~halts (TM_from_str "1RB1RE_0LC1LG_---1RD_1LE0RA_0LG1RF_0RC0RD_1RG1LD") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat E E D [1] [1] [1;0;1] [1] [0;0;1;0;1;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1] [1;0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1111 d1a=- *)
Lemma sbc7_20205_09 : ~halts (TM_from_str "1RB1RE_0LC1LG_1LF0LD_0RE---_1LC0RA_1RG1LB_0RG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RG_1RF0RD_0LE---_1RC0LA_1LG1RB_0LG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C F [0] [0] [1;0] [0] [1;1;1;0] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=00011 d1=11111 d1a=111 *)
Lemma sbc7_20205_10 : ~halts (TM_from_str "1RB1RE_0LC1RA_0LD1LC_1LA1LC_0RA0RF_1LB0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [1] [1;1] [1] [0;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=00011 d1=11111 d1a=111 *)
Lemma sbc7_20205_11 : ~halts (TM_from_str "1RB1RE_0LC1RA_0LD1LC_1LA1LC_0RA0RF_1LC0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [1] [1;1] [1] [0;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=00011 d1=11111 d1a=111 *)
Lemma sbc7_20205_12 : ~halts (TM_from_str "1RB1RE_0LC1RA_0LD1LC_1LA1LC_0RA0RF_1RC0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [1] [1;1] [1] [0;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=00011 d1=11111 d1a=111 *)
Lemma sbc7_20205_13 : ~halts (TM_from_str "1RB1RE_0LC1RA_0LD1LC_1LA1RB_0RA0RF_1LB0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [1] [1;1] [1] [0;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=00011 d1=11111 d1a=111 *)
Lemma sbc7_20205_14 : ~halts (TM_from_str "1RB1RE_0LC1RA_0LD1LC_1LA1RB_0RA0RF_1LC0RG_---0RB") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat C A G [1] [1] [1;1] [1] [0;0;0;1;1] [1;1;1;1;1] [1;1;1;1;1] [1;1;1] [0;0;1;1] 15000%N. Qed.
