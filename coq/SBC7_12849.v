(* SBC7_12849.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12849) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=110101 d1=101101 d1a=1 *)
Lemma sbc7_12849_00 : ~halts (TM_from_str "1RB---_1LC0RG_0LE1LD_0RE1RG_1RA1RF_0RC1RD_1LC0LG") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat D B C [1] [1] [1;0;0] [1] [1;1;0;1;0;1] [1;0;1;1;0;1] [1;0;0;1;0;0] [1] [0;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12849_01 : ~halts (TM_from_str "1RB---_1LC0RG_0LF1RD_0RB0LE_1RC0LC_1LA1LB_0LE1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0RF1LD_0LB0RE_1LC0RC_1RA1RB_0RE1LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C F [1] [1] [1;0] [1] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12849_02 : ~halts (TM_from_str "1RB---_1LC0RG_0RC0LD_1LE1RC_1RF0LD_0LD0RA_0RF1LC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12849_03 : ~halts (TM_from_str "1RB---_1LC0RG_0RD1LC_1RF0LE_1LD1RC_0LE0RA_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12849_04 : ~halts (TM_from_str "1RB---_1LC0RG_0RD1LD_1LE1LF_0LB0LD_1LA0RE_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LD1RD_1RE1RF_0RB0RD_1RA0LE_1LB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat G E F [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12849_05 : ~halts (TM_from_str "1RB---_1LC0RG_0RE0LD_1LE1RC_1RF0LD_0LD0RA_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=6 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12849_06 : ~halts (TM_from_str "1RB---_1LC0RG_0RF0LD_1RE0LB_0LF0RA_1RA1LD_0RE1RA") c0.
Proof. solve_sbc7b_vm 5000%N 6%nat D B E [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_12849_07 : ~halts (TM_from_str "1RB---_1LC0RG_0RG1LD_0LE1LA_0RF0LC_1LA0RF_1LB1RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_0LG1RD_0RE1RA_0LF0RC_1RA0LF_1RB1LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F C D [0] [0] [0;1] [0] [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12849_08 : ~halts (TM_from_str "1RB---_1LC0RG_1LB0LD_0LE0RF_1RF0LF_0RA1RB_1RC0LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0100 d1=1100 d1a=- *)
Lemma sbc7_12849_09 : ~halts (TM_from_str "1RB---_1LC0RG_1LD0LC_0LE0RA_1LF0RC_0RD1RF_0RD0LB") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D B [0] [0] [1;0] [0] [0;1;0;0] [1;1;0;0] [1;0;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_12849_10 : ~halts (TM_from_str "1RB---_1LC0RG_1LD1RC_1LF1LE_1LG0LD_1LG1LA_1RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RD1LC_1RF1RE_1RG0RD_1RG1RA_1LB0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=7 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12849_11 : ~halts (TM_from_str "1RB---_1LC0RG_1LE0RD_0RB0LD_1RF1RD_0RA0RE_0RE0LD") c0.
Proof. solve_sbc7b_vm 5000%N 7%nat E E B [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_12849_12 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1LD_0LB0RD_0LF0RD_0RA0LC_1RF0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1RE1RD_0RB0LD_0RF0LD_0LA0RC_1LF0RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A C B [0] [1] [1;0] [1] [0;1;0;1] [0;1;0;0] [1;0;1;0] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12849_13 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1RD_0RE1LD_1RF0LC_1LD0RA_0RF0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12849_14 : ~halts (TM_from_str "1RB---_1LC0RG_1LE1RD_0RE1LD_1RF0LC_1LD0RA_0RF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E A G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.
