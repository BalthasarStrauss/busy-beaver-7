(* SBC7_20042.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20042) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_20042_00 : ~halts (TM_from_str "1RB1RB_1LB1LC_0LD1RG_1LE1LC_1LF0LE_0RA0RC_---0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RB1RC_0RD1LG_1RE1RC_1RF0RE_0LA0LC_---0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B C E [1] [1] [0;0;1] [1] [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_20042_01 : ~halts (TM_from_str "1RB1RB_1LC---_0RA0LD_1RE1LG_1RF0RE_0LA0RD_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_20042_02 : ~halts (TM_from_str "1RB1RB_1LC---_0RA0LD_1RE1LG_1RF0RE_1LC0RD_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_20042_03 : ~halts (TM_from_str "1RB1RB_1LC---_1RE0LD_1RE1LG_1RF0RE_0LA0RD_0RG0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B E F [0] [1] [1;0] [1] [0;1;0;1] [0;1;1;1] [1;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20042_04 : ~halts (TM_from_str "1RB1RB_1LC0LB_1RF0RD_0RF1LE_0LB---_0LA0RG_1RC1RE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C G D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20042_05 : ~halts (TM_from_str "1RB1RB_1LC0LD_1RD0LB_0LA0RE_1RF0LB_1RD0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20042_06 : ~halts (TM_from_str "1RB1RB_1LC0LD_1RD0LB_0LA0RE_1RF0LD_1RD0RG_0RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=1 d0=110111 d1=111111 d1a=- *)
Lemma sbc7_20042_07 : ~halts (TM_from_str "1RB1RB_1LC0LD_1RD1LB_1LG1LE_1RF1RB_1RC0RE_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0RD_1LD1RB_1RG1RE_1LF1LB_1LC0LE_---0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat F B D [1] [1] [0;1;1] [1] [1;1;0;1;1;1] [1;1;1;1;1;1] [0;1;1;0;1;1] (@nil Sym) [0;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=100110 d1=010110 d1a=01 *)
Lemma sbc7_20042_08 : ~halts (TM_from_str "1RB1RB_1LC0LE_1RB0LD_0LE---_1LB1LF_1RG0RA_1LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0RE_1LB0RD_0RE---_1RB1RF_1LG0LA_1RG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat A E D [0] [0] [0;0;1] [0] [1;0;0;1;1;0] [0;1;0;1;1;0] [0;0;1;0;0;1] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1101 d1a=11 *)
Lemma sbc7_20042_09 : ~halts (TM_from_str "1RB1RB_1LC0LF_1RE1LD_1LB0RF_0RA0RD_0LC0LG_0RC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0RF_1LE1RD_1RB0LF_0LA0LD_0RC0RG_0LC---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [1;0;0;1] [1;1;0;1] [1;0;1;0] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=7 qL=1 qR=0 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_20042_10 : ~halts (TM_from_str "1RB1RB_1LC0LG_0RD0LC_1LE1RG_0LF---_1LB1LA_1RC0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0RG_0LD0RC_1RE1LG_0RF---_1RB1RA_1LC0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 7%nat G C B [1] [0] [0;1;1] [0] [0;1;1;0;0;1] [0;0;1;0;0;1] [0;1;1;0;1;1] (@nil Sym) [1;0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20042_11 : ~halts (TM_from_str "1RB1RB_1LC0LG_0RE1RD_0LF1RC_1LD1RC_---1LB_0LA0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0RG_0LE1LD_0RF1LC_1RD1LC_---1RB_0RA0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_20042_12 : ~halts (TM_from_str "1RB1RB_1LC0LG_1RF0LD_0LE---_0LB1LF_1RG0RA_0LF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_20042_13 : ~halts (TM_from_str "1RB1RB_1LC0LG_1RF0LD_0LE---_0LB1LF_1RG0RA_1LF1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_20042_14 : ~halts (TM_from_str "1RB1RB_1LC0LG_1RF0LD_0LE---_0LB1LF_1RG0RA_1RD1RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E F A [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.
