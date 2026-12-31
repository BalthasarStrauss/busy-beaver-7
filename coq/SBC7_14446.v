(* SBC7_14446.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 14446) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_14446_00 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0LF_0LA0LE_1LC0RA_0LD0RF_0RA---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LB_1RD0RF_0RA0RE_1RC0LA_0RD0LF_0LA---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C D [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_14446_01 : ~halts (TM_from_str "1RB0LG_1RC0RB_1LD0RF_0RD0LE_0LA0LF_1RA1LD_---1RB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat E C B [0] [1] [1;0;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;0;1;0;0] [1;1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=0 d0=010110 d1=110110 d1a=1 *)
Lemma sbc7_14446_02 : ~halts (TM_from_str "1RB0LG_1RC0RB_1RD1LB_0RE0RA_0LF0LD_1LA---_0LF1LD") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A B A [1] [0] [0;0;1] [0] [0;1;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1] [0;1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14446_03 : ~halts (TM_from_str "1RB0LG_1RC0RB_1RD1LC_0LC0LE_1RF0RE_---1RA_1LB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=5 qL=1 qR=0 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_14446_04 : ~halts (TM_from_str "1RB0LG_1RC0RB_1RD1LE_0LC1RF_0RD1LE_---1RA_1LB1LA") c0.
Proof. solve_sbc7b_vm 5000%N 5%nat B B A [1] [0] [0;1] [0] [1;1;1;0] [0;1;1;0] [0;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=1 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_14446_05 : ~halts (TM_from_str "1RB0LG_1RC0RC_0LD0RE_0LF1LB_1LF0RF_0LA1LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LC_0RD0LE_0RF1RB_1RF0LF_0RA1RC_---1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat F E F [0] [1] [0;1;1] [1] [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;1;0;1;1] [0;0;1] [0;0;1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14446_06 : ~halts (TM_from_str "1RB0LG_1RC0RC_1RD0LE_1LC0RF_0LA1RD_1LA0RE_---1RD") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E D E [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=001 d1=111 d1a=11 *)
Lemma sbc7_14446_07 : ~halts (TM_from_str "1RB0LG_1RC0RC_1RD1RD_0RE0RF_0LF---_1LA0RC_0LA1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D C [0] [1] [1] [1] [0;0;1] [1;1;1] [1;1;1] [1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=1010 d1=1011 d1a=1 *)
Lemma sbc7_14446_08 : ~halts (TM_from_str "1RB0LG_1RC0RD_0LB---_1RE0LF_1LD0RA_0RE1LA_1RD0LG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D A [0] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14446_09 : ~halts (TM_from_str "1RB0LG_1RC0RD_0RD---_0LE1RG_1RF0LC_1LA0RC_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14446_10 : ~halts (TM_from_str "1RB0LG_1RC0RD_0RD---_0LE1RG_1RF0LE_1LA0RC_0RF0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat G D F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_14446_11 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LB---_1LF0RE_1LA0RF_0LA0LF_1RD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LD_1RB---_1RF0LE_1RA0LF_0RA0RF_1LD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D A F [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_14446_12 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LB0RA_0LC0RE_0LF---_1LG0RF_0LD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LD_1RB0LA_0RC0LE_0RF---_1RG0LF_0RD0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C G [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_14446_13 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LB0RA_0LC0RE_0LF0RF_1LG---_0LD0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RG_1LC0LD_1RB0LA_0RC0LE_0RF0LF_1RG---_0RD0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C G [1] [0] [0;1;1] [0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=2 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_14446_14 : ~halts (TM_from_str "1RB0LG_1RC0RD_1LB1RF_1RG1LE_1LB0RA_1RD0RC_1LD---") c0.
Proof. solve_sbc7b_vm 5000%N 2%nat B F C [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
