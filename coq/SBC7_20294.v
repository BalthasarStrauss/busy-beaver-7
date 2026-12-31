(* SBC7_20294.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20294) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20294_00 : ~halts (TM_from_str "1RB1RF_0RC---_1LD1RE_1RC0LG_1RF0RA_0RD0RE_1LD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_20294_01 : ~halts (TM_from_str "1RB1RF_0RC---_1LD1RE_1RC0LG_1RF0RA_0RD0RE_1LD1RG") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat G F A [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=011010 d1=010010 d1a=01 *)
Lemma sbc7_20294_02 : ~halts (TM_from_str "1RB1RF_0RC---_1RD0RF_1LE0RA_1RF0LF_0LG0RB_1LE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat G C B [0] [0] [0;1;0] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;0;0;1;0] [0;1] [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=101001 d1=001001 d1a=- *)
Lemma sbc7_20294_03 : ~halts (TM_from_str "1RB1RF_0RC---_1RD0RF_1LE0RA_1RF0LF_0LG0RB_1LE0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F C D [0] [0] [1;0;0] [0] [1;0;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_20294_04 : ~halts (TM_from_str "1RB1RF_0RC0LB_0RD0RB_1RE1RA_0LA1LF_0LE0LG_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [0] [0;1;0] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;1;0;0;1;0] [1] [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20294_05 : ~halts (TM_from_str "1RB1RF_0RC0LD_0LD1LA_0LE1LD_1RE1RC_0RA0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20294_06 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LA---_0LF0LE_0RA1LD_1RG1LD_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_20294_07 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LA---_0LF0LE_0RA1RD_1RG1LD_0RA0RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A G [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20294_08 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LA---_1RE1LD_1RA1LB_0RA0RG_0RC0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20294_09 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LA---_1RE1LD_1RA1LB_0RA0RG_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0011 d1=0111 d1a=01 *)
Lemma sbc7_20294_10 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LA---_1RG0LE_1LD0LF_0RG1RE_1RA0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [1] [1;0] [1] [0;0;1;1] [0;1;1;1] [1;0;1;0] [0;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20294_11 : ~halts (TM_from_str "1RB1RF_0RC0LD_1LD0RD_0LE1LG_1RF1LC_0RC0LB_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RD_1RD0LD_0RE1RG_1LF1RC_0LC0RB_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20294_12 : ~halts (TM_from_str "1RB1RF_0RC0LE_0LD1LA_0LE1LD_1RE1RC_0RA0RG_---0RA") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat D G F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_20294_13 : ~halts (TM_from_str "1RB1RF_0RC0LE_0RD0LF_1RE0RG_1LB1RB_1LA1LB_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_20294_14 : ~halts (TM_from_str "1RB1RF_0RC0LE_1RD0LF_1LB0RG_1LA1LF_0LB0LD_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_0LC0RE_1LD0RF_1RB0LG_1RA1RF_0RB0RD_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat D E D [1] [0] [0;0;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.
