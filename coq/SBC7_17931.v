(* SBC7_17931.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17931) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17931_00 : ~halts (TM_from_str "1RB---_1LC0LF_1RE0LD_1LB0RG_0RA1RF_0LC1LG_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1LE0RD_1RB0LG_0LA1LF_0RC1RG_1LE0LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat A B C [0] [1] [1;0] [1] [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17931_01 : ~halts (TM_from_str "1RB---_1LC0LF_1RF1LD_1LE0RE_0LC0RG_0RD0LG_0LC1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RF_1LF1RD_1RE0LE_0RC0LG_0LD0RG_0RC1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D G [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17931_02 : ~halts (TM_from_str "1RB---_1LC0LG_1LD0RD_0LF0RE_0LF1LA_1RG1LC_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1RD0LD_0RF0LE_0RF1RA_1LG1RC_0LC0RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_17931_03 : ~halts (TM_from_str "1RB---_1LC0LG_1RF1LD_1LE0RE_0LC0RB_0LE0RD_1LA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0RG_1LF1RD_1RE0LE_0RC0LB_0RE0LD_1RA0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D A [0] [1] [0;1] [1] [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17931_04 : ~halts (TM_from_str "1RB---_1LC0RA_1RF0LD_1RE0RC_0LF0RA_0RD1LG_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LA_1LF0RD_1LE0LC_0RF0LA_0LD1RG_0RC0RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17931_05 : ~halts (TM_from_str "1RB---_1LC0RC_0LD1LD_1RE1LF_0RB0RE_0LG0LA_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RD1RD_1LE1RF_0LB0LE_0RG0RA_1RD0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D G [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17931_06 : ~halts (TM_from_str "1RB---_1LC0RC_0LE0LD_0RE0LC_1RF1LB_0RB1RG_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RE0RD_0LE0RC_1LF1RB_0LB1LG_1LA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B E C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17931_07 : ~halts (TM_from_str "1RB---_1LC0RC_0LF1RD_0RB0LE_0LF0RD_1RD1LG_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_0RF1LD_0LB0RE_0RF0LD_1LD1RG_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17931_08 : ~halts (TM_from_str "1RB---_1LC0RC_1RF0LD_1LE1LF_0LC0LE_0RG0RA_0LB1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LC_1LF0RD_1RE1RF_0RC0RE_0LG0LA_0RB1LG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=3 qL=1 qR=0 d0=1010 d1=1011 d1a=- *)
Lemma sbc7_17931_09 : ~halts (TM_from_str "1RB---_1LC0RD_0RG0LD_1RE1LF_1RB0RA_0RF0LB_1LE0RG") c0.
Proof. solve_sbc7b_vm 5000%N 3%nat F A D [1] [0] [0;1] [0] [1;0;1;0] [1;0;1;1] [0;1;0;1] (@nil Sym) [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_17931_10 : ~halts (TM_from_str "1RB---_1LC0RD_1LF0LD_0RE1LA_0LC1LF_1RG0LB_---0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1RF0RD_0LE1RA_0RC1RF_1LG0RB_---0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_17931_11 : ~halts (TM_from_str "1RB---_1LC0RD_1LF0LD_0RE1LA_0LC1LG_0RE0LB_1RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1RF0RD_0LE1RA_0RC1RG_0LE0RB_1LG0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_17931_12 : ~halts (TM_from_str "1RB---_1LC0RD_1LF0LD_0RE1LA_0LC1LG_1RG0LB_1RG0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1RF0RD_0LE1RA_0RC1RG_1LG0RB_1LG0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0101 d1=1101 d1a=1 *)
Lemma sbc7_17931_13 : ~halts (TM_from_str "1RB---_1LC0RD_1LF0LD_0RE1LA_0LF1LF_1RG0LB_0LE0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LD_1RF0RD_0LE1RA_0RF1RF_1LG0RB_0RE0LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B F C [0] [1] [1;0] [1] [0;1;0;1] [1;1;0;1] [1;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7B mir=False T0=5000 bsz=4 qL=1 qR=1 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17931_14 : ~halts (TM_from_str "1RB---_1LC0RD_1LF0RB_0RE0LB_1RC1RD_1RE1LG_0LA0LB") c0.
Proof. solve_sbc7b_vm 5000%N 4%nat F D B [1] [1] [1;0;1] [1] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;0;1;1;0;1] [1] [0;1;0;0] 15000%N. Qed.
