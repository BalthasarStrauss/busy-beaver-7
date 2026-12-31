(* SBC7_17507.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 17507) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17507_00 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RF_0LE0LG_1LB1LC_0LA0RG_0LE1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LF_0RE0RG_1RB1RC_0RA0LG_0RE1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_17507_01 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RG_1LE1LB_0LA1LF_0LG0LD_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LG_1RE1RB_0RA1RF_0RG0RD_0LB0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G F D [0] [1] [0;1] [1] [1;0;1;1;1;1] [1;1;1;1;1;1] [0;1;0;1;0;1] [1;1] [0;1;1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17507_02 : ~halts (TM_from_str "1RB---_0RC0LF_1LD0RG_1LE1RB_0RC0RB_1LC0LD_0LA1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RF_1RD0LG_1RE1LB_0LC0LB_1RC0RD_0RA1RG")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [1] [1;0] [1] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17507_03 : ~halts (TM_from_str "1RB---_0RC0LG_1LD0RF_0LE0LD_1LB1LC_0LA0RG_0LA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD0LF_0RE0RD_1RB1RC_0RA0LG_0RA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_17507_04 : ~halts (TM_from_str "1RB---_0RC0LG_1LD1RB_0RE0LE_0LF1LE_1LB1LC_0LA0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0RG_1RD1LB_0LE0RE_0RF1RE_1RB1RC_0RA0LD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C F D [0] [0] [1;0] [0] [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=0 qR=0 d0=10 d1=11 d1a=11 *)
Lemma sbc7_17507_05 : ~halts (TM_from_str "1RB---_0RC0RA_1LD0LA_1LD0LE_0LF0LG_1LA0RA_1LE1RC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LA_1RD0RA_1RD0RE_0RF0RG_1RA0LA_1RE1LC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat C E G [0] [0] [1] [0] [1;0] [1;1] [1;1] [1;1] [0;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=0 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_17507_06 : ~halts (TM_from_str "1RB---_0RC0RC_1LD0RF_0LE0RG_0RA1LC_0LD1LG_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LC_1RD0LF_0RE0LG_0LA1RC_0RD1RG_1RA0RF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat C E D [0] [0] [1;0] [0] [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_17507_07 : ~halts (TM_from_str "1RB---_0RC0RE_1LD0RA_1RB0LF_1LC1LD_1LG1LD_0LD0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LE_1RD0LA_1LB0RF_1RC1RD_1RG1RD_0RD0RA")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat E D F [0] [1] [1] [1] [0;1] [1;1] [1;1] [1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=0 qR=0 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_17507_08 : ~halts (TM_from_str "1RB---_0RC0RF_1LD0RD_0LE1RB_1LA1LF_0LG0LD_1LC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD0LD_0RE1LB_1RA1RF_0RG0RD_1RC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat C G D [0] [0] [1;0] [0] [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0001 d1=0111 d1a=011 *)
Lemma sbc7_17507_09 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1LA_1LE0LG_0RF0LC_1RB1RB_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD1RA_1RE0RG_0LF0RC_1LB1LB_0RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [0] [1] [1;0] [1] [0;0;0;1] [0;1;1;1] [1;0;1;0] [0;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=1 qR=1 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_17507_10 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1LA_1LE0LG_0RF1LC_1RB0LE_0LE1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD1RA_1RE0RG_0LF1RC_1LB0RE_0RE1RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat B C G [1] [1] [0;1] [1] [0;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [0;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_17507_11 : ~halts (TM_from_str "1RB---_0RC0RF_1LD1LA_1LE0LG_0RF1LC_1RB1RB_0LE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LF_1RD1RA_1RE0RG_0LF1RC_1LB1LB_0RE0RC")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat F D E [0] [1] [1;0] [1] [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=2 qL=1 qR=0 d0=111110 d1=111111 d1a=- *)
Lemma sbc7_17507_12 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LA_1LE0LC_0RF1LF_1LC1RB_0RC0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RA_1RE0RC_0LF1RF_1RC1LB_0LC0LF")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 2%nat B C F [1] [0] [0;0;1] [0] [1;1;1;1;1;0] [1;1;1;1;1;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1;0] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=3 qL=0 qR=1 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_17507_13 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LA_1LE0LE_0RF1LC_0LD1RB_0RE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RA_1RE0RE_0LF1RC_0RD1LB_0LE1RE")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 3%nat G E D [0] [1] [1;0] [1] [0;1;1;1] [1;1;1;1] [1;0;1;0] [1] [1;1;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=5 qL=1 qR=0 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_17507_14 : ~halts (TM_from_str "1RB---_0RC0RG_1LD1LC_1LE1LA_1RF0LF_0LB1RB_1LF1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LG_1RD1RC_1RE1RA_1LF0RF_0RB1LB_1RF1LB")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 5%nat B B F [1] [0] [0;1] [0] [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.
