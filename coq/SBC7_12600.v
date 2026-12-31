(* SBC7_12600.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12600) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_12600_00 : ~halts (TM_from_str "1RB0LE_0RC1RF_0LD---_1LA0RF_1LA1RD_1RD1RG_0RA0LD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D G [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1110 d1=1010 d1a=1 *)
Lemma sbc7_12600_01 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RA_0LA1RG_0RC1LD_0RC---_1RB0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C B [0] [0] [1;0] [0] [1;1;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12600_02 : ~halts (TM_from_str "1RB0LE_0RC1RF_1LD1RG_0LA0RB_1RC0LB_0LE---_0RD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A C D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12600_03 : ~halts (TM_from_str "1RB0LE_1LC0LE_0RF0LD_1LA---_0LC1RC_1RB1LG_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0RE_0LF0RD_1RA---_0RC1LC_1LB1RG_0RG0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F A C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12600_04 : ~halts (TM_from_str "1RB0LE_1LC0RD_0LE0RB_1LC1LF_1LF---_1RG0LG_0LA1RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_0RE0LB_1RC1RF_1RF---_1LG0RG_0RA1LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F A [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_12600_05 : ~halts (TM_from_str "1RB0LE_1LC0RD_1LA1LB_1RB1RA_0LB0LF_0RG---_0RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1RA1RB_1LB1LA_0RB0RF_0LG---_0LD---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B E B [1] [0] [0;0;1] [0] [1;1;1;1;0;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12600_06 : ~halts (TM_from_str "1RB0LE_1LC0RD_1RB1LA_1LE0RB_0LF---_0RC1LG_0LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC0LD_1LB1RA_1RE0LB_0RF---_0LC1RG_0RA0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B G E [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12600_07 : ~halts (TM_from_str "1RB0LE_1LC0RE_1RF1LD_0RA1RB_0RF0LB_0LB0RG_0LD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D B F [1] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=0111 d1a=011 *)
Lemma sbc7_12600_08 : ~halts (TM_from_str "1RB0LE_1LC0RF_0LD1RD_1RA0LA_0RB1RE_1RE1RG_1RB---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A E F [0] [1] [0;1] [1] [1;0;0;1] [0;1;1;1] [0;1;0;1] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12600_09 : ~halts (TM_from_str "1RB0LE_1LC0RF_0RD0RC_0RB0LE_1LA1RC_1RG---_1LD0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat A F D [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12600_10 : ~halts (TM_from_str "1RB0LE_1LC0RF_1RB1LD_0RE1RG_1LB0RA_0LE1RD_---0RC") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat C E B [1] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12600_11 : ~halts (TM_from_str "1RB0LE_1LC1LE_---0LD_1RA1LF_0LD0RE_0LA1LG_1RG1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1RE_---0RD_1LA1RF_0RD0LE_0RA1RG_1LG1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D A [1] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12600_12 : ~halts (TM_from_str "1RB0LE_1LC1LE_0RG0LD_1RA1LF_---0RF_0LD1RC_1LD0RA") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [1] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12600_13 : ~halts (TM_from_str "1RB0LE_1LC1RC_0LE0RD_0LA0RB_1LF0LG_0RE0LD_1RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RE_1RC1LC_0RE0LD_0RA0LB_1RF0RG_0LE0RD_1LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E D [0] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=0 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12600_14 : ~halts (TM_from_str "1RB0LE_1LC1RF_0LE0RD_1RC0RB_1LA1RE_1RG0RD_---0RD") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat E D F [0] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.
