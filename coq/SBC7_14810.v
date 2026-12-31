(* SBC7_14810.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14810) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14810_00 : ~halts (TM_from_str "1RB0RE_0LC0RC_1LD1RC_1RA0LB_0RA1RF_0LD0RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14810_01 : ~halts (TM_from_str "1RB0RE_0LC0RC_1LD1RC_1RA0LB_0RA1RF_0LD0RG_1RC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14810_02 : ~halts (TM_from_str "1RB0RE_0LC0RC_1LD1RC_1RA0LB_0RA1RF_0LG0LF_---0LC") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D E C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=0 d0=000110 d1=010110 d1a=01 *)
Lemma sbc7_14810_03 : ~halts (TM_from_str "1RB0RE_0LC0RC_1LD1RC_1RA0LB_0RA1RF_0LG1LF_---0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat C A E [0] [0] [0;1;0] [0] [0;0;0;1;1;0] [0;1;0;1;1;0] [0;1;0;0;1;0] [0;1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14810_04 : ~halts (TM_from_str "1RB0RE_0LC0RC_1LF1RD_1LE0RG_0RA0LB_1RA0LB_0RB---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14810_05 : ~halts (TM_from_str "1RB0RE_0LC0RC_1LF1RD_1LE0RG_0RA0LB_1RA0LB_0RF---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_14810_06 : ~halts (TM_from_str "1RB0RE_0LC0RC_1LF1RD_1LE0RG_0RA0LB_1RA0LB_1LC---") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F E C [1] [0] [0;0;1] [0] [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14810_07 : ~halts (TM_from_str "1RB0RE_0LC0RC_1RE0LD_0RC0LF_1LD1LG_1LA---_0LA1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LC_1LE0RD_0LC0RF_1RD1RG_1RA---_0RA1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E F A [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1000 d1a=- *)
Lemma sbc7_14810_08 : ~halts (TM_from_str "1RB0RE_0LC0RD_1LF1LA_1RA---_0RG1LC_0LA0RF_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LE_0RC0LD_1RF1RA_1LA---_0LG1RC_0RA0LF_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A A F [1] [0] [0;1] [0] [1;0;1;0] [1;0;0;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14810_09 : ~halts (TM_from_str "1RB0RE_0LC0RD_1RB1LC_0LE1LB_1RF0RF_1LG1RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14810_10 : ~halts (TM_from_str "1RB0RE_0LC0RD_1RB1LC_0LE1LB_1RF0RG_1RA0LB_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14810_11 : ~halts (TM_from_str "1RB0RE_0LC0RD_1RB1LC_0LE1LB_1RF0RG_1RA1RA_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14810_12 : ~halts (TM_from_str "1RB0RE_0LC0RD_1RB1LC_1LE1LB_1RF0RF_0LG1RA_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14810_13 : ~halts (TM_from_str "1RB0RE_0LC0RD_1RB1LC_1LE1LB_1RF0RF_1LG1RA_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_14810_14 : ~halts (TM_from_str "1RB0RE_0LC0RD_1RB1LC_1LE1LB_1RF0RF_1RG1RA_0LF---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E A [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
