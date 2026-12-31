(* SBC7_20129.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 20129) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20129_00 : ~halts (TM_from_str "1RB1RC_1RC0RG_1RD1RF_1LD0LE_0LA1LE_0LA0RB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20129_01 : ~halts (TM_from_str "1RB1RC_1RC0RG_1RD1RF_1LD0LE_0LA1LE_1RD0RB_---1RF") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat E B F [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=0 qR=1 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_20129_02 : ~halts (TM_from_str "1RB1RC_1RC1LC_1LA0RD_1LE1RB_1LF0LE_0LB0LG_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RC_1RA0LD_1RE1LB_1RF0RE_0RB0RG_---1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat D F E [0] [1] [1;1;0] [1] [0;0;1;1;0;1] [1;0;1;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=0 qR=1 d0=000101 d1=100101 d1a=1 *)
Lemma sbc7_20129_03 : ~halts (TM_from_str "1RB1RC_1RC1LD_0LB0RG_1LE0RE_0LA0RF_1LC0RB_---1RA") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat A C B [0] [1] [1;1;0] [1] [0;0;0;1;0;1] [1;0;0;1;0;1] [1;1;0;1;1;0] [1] [1;1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20129_04 : ~halts (TM_from_str "1RB1RC_1RC1LD_0RD0LG_1LE0RE_0LB1LF_0RA---_0LB0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RD_0LD0RG_1RE0LE_0RB1RF_0LA---_0RB0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20129_05 : ~halts (TM_from_str "1RB1RC_1RC1LD_0RD0LG_1LE0RE_0LB1RF_0LA0LC_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RD_0LD0RG_1RE0LE_0RB1LF_0RA0RC_0RB---")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_20129_06 : ~halts (TM_from_str "1RB1RC_1RC1LD_0RD1RE_1LE0RE_0LB1LF_0RA0LG_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RD_0LD1LE_1RE0LE_0RB1RF_0LA0RG_---0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D B E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_20129_07 : ~halts (TM_from_str "1RB1RC_1RC1LE_1RD0RF_1LB1LG_0LD0LB_0RA---_1LF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RE_1LD0LF_1RB1RG_0RD0RB_0LA---_1RF0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D E B [1] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=1 d0=111 d1=110 d1a=1 *)
Lemma sbc7_20129_08 : ~halts (TM_from_str "1RB1RC_1RC1LE_1RD1RD_0RE1RA_1LF0RC_0LG1LB_---0LE") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F C A [1] [1] [0;0] [1] [1;1;1] [1;1;0] [1;1;1] [1] [1;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_20129_09 : ~halts (TM_from_str "1RB1RC_1RC1LF_1RD0RC_1LE0RB_1RA0LB_0RF0LG_1LE---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=11 *)
Lemma sbc7_20129_10 : ~halts (TM_from_str "1RB1RC_1RC1LF_1RD0RG_1LE0RB_1RA0LB_0RF0LD_1RD---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat B D C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20129_11 : ~halts (TM_from_str "1RB1RC_1RC1LG_0LD1RE_0LA1LD_0RA0RF_0LC0RB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20129_12 : ~halts (TM_from_str "1RB1RC_1RC1LG_0LD1RE_0LA1LD_0RA0RF_0LD0RB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=100 d1=111 d1a=111 *)
Lemma sbc7_20129_13 : ~halts (TM_from_str "1RB1RC_1RC1LG_0LD1RE_0LA1LD_0RA0RF_0LG0RB_0RC---") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat D F E [1] [0] [1] [0] [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_20129_14 : ~halts (TM_from_str "1RB1RC_1RC1LG_1LD0RA_1LB1LE_1LF1RC_---1LD_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_1LC1RG_1RD0LA_1RB1RE_1RF1LC_---1RD_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A F D [0] [1] [1;0] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [0;1;1;1;1] 15000%N. Qed.
