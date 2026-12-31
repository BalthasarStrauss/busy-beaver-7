(* SBC7_17517.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17517) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17517_00 : ~halts (TM_from_str "1RB---_1LC1RG_0LD0LC_1LE0LA_0LF0RG_1RF0RG_0RB0RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0RD0RC_1RE0RA_0RF0LG_1LF0LG_0LB0LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=6 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17517_01 : ~halts (TM_from_str "1RB---_1LC1RG_0LD0LC_1LE0LA_0LF0RG_1RF0RG_0RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0RD0RC_1RE0RA_0RF0LG_1LF0LG_0LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 6%nat B D C [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=1 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17517_02 : ~halts (TM_from_str "1RB---_1LC1RG_0LF0LD_0LE0RA_1LC1LF_0RA0LC_0RC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0RF0RD_0RE0LA_1RC1RF_0LA0RC_0LC0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat B D C [1] [0] [0;1;1] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [0;1;1;0;1;1] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17517_03 : ~halts (TM_from_str "1RB---_1LC1RG_0RF0LD_1LE1LA_0LC1LC_1RB0LE_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0LF0RD_1RE1RA_0RC1RC_1LB0RE_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D C [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0000 d1=0010 d1a=1 *)
Lemma sbc7_17517_04 : ~halts (TM_from_str "1RB---_1LC1RG_1RE0LD_1LB0LC_1RA0RF_0LG0RC_1RE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1LE0RD_1RB0RC_1LA0LF_0RG0LC_1LE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D C [1] [0] [1] [0] [0;0;0;0] [0;0;1;0] [1;1;1;1] [1] [0;0;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17517_05 : ~halts (TM_from_str "1RB---_1LC1RG_1RG0LD_1LE0RA_1LF0LF_0LC0LB_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1LG0RD_1RE0LA_1RF0RF_0RC0RB_0RD0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17517_06 : ~halts (TM_from_str "1RB---_1LC1RG_1RG0LD_1LE0RA_1LF0LF_0LC0LB_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_1LG0RD_1RE0LA_1RF0RF_0RC0RB_0RG0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B D F [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17517_07 : ~halts (TM_from_str "1RB---_1RC0LD_0LB1LA_0LG1RE_0RF1RD_1LD1RE_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_0RB1RA_0RG1LE_0LF1LD_1RD1LE_1LA1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F G B [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17517_08 : ~halts (TM_from_str "1RB---_1RC0LD_1LB0RE_1LF0RB_1LA1LB_1LB0LG_0LB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RB0LE_1RF0LB_1RA1RB_1RB0RG_0RB1RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C D G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=000100 d1=100100 d1a=1 *)
Lemma sbc7_17517_09 : ~halts (TM_from_str "1RB---_1RC0LD_1LD1RB_0LF1RE_0LB0RC_0LA0LG_1RB1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RD_1RD1LB_0RF1LE_0RB0LC_0RA0RG_1LB1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C F B [0] [0] [1;1;0] [0] [0;0;0;1;0;0] [1;0;0;1;0;0] [1;1;0;1;1;0] [1] [0;1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17517_10 : ~halts (TM_from_str "1RB---_1RC0LE_0RD0LB_1LE0RG_0LF1RC_1RA1LD_1LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_0LD0RB_1RE0LG_0RF1LC_1LA1RD_1RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat D F E [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17517_11 : ~halts (TM_from_str "1RB---_1RC0LE_1LD0LG_0LA0RE_1LC1RF_1LB1RC_0LB0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RE_1RD0RG_0RA0LE_1RC1LF_1RB1LC_0RB0LE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F E G [1] [0] [0;1] [0] [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [0;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=0 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_17517_12 : ~halts (TM_from_str "1RB---_1RC0LF_0LD0LG_1LE0RE_0RF0LG_1LC0LA_0LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_0RD0RG_1RE0LE_0LF0RG_1RC0RA_0RB0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C B C [1] [0] [1;0] [0] [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [1;0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17517_13 : ~halts (TM_from_str "1RB---_1RC0LF_0LD0RE_1RC1LD_1LF0RD_1LG0LA_1LB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0RF_0RD0LE_1LC1RD_1RF0LD_1RG0RA_1RB1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E G B [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17517_14 : ~halts (TM_from_str "1RB---_1RC0RA_1LD1RC_0LG0LE_1LD1RF_1LF0LD_1LA0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1LC0LA_1RD1LC_0RG0RE_1RD1LF_1RF0RD_1RA0LA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E D [1] [0] [1] [0] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.
