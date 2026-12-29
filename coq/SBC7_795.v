(* SBC7_795.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 795) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_795_00 : ~halts (TM_from_str "1RB---_1LC0RG_1RG0LD_1LE1LA_0LF0LF_0LC1RB_1RB1LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LG0RD_1RE1RA_0RF0RF_0RC1LB_1LB1RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_795_01 : ~halts (TM_from_str "1RB---_1LC0RG_1RG0LD_1LE1LG_0LF0LF_0LC1RB_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LG0RD_1RE1RG_0RF0RF_0RC1LB_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_795_02 : ~halts (TM_from_str "1RB---_1LC0RG_1RG0LD_1LE1LG_1LF0LF_0LC1RB_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LG0RD_1RE1RG_1RF0RF_0RC1LB_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_795_03 : ~halts (TM_from_str "1RB---_1LC0RG_1RG0LD_1LE1LG_1RF0LF_0LC1RB_1RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LG_1LG0RD_1RE1RG_1LF0RF_0RC1LB_1LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_795_04 : ~halts (TM_from_str "1RB---_1LC1LB_0LA1LD_1LE0RF_1RD0LB_1RB1RG_1RD0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RB_0RA1RD_1RE0LF_1LD0RB_1LB1LG_1LD0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_795_05 : ~halts (TM_from_str "1RB---_1LC1LB_0LA1LD_1LE0RF_1RD0LB_1RB1RG_1RG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RB_0RA1RD_1RE0LF_1LD0RB_1LB1LG_1LG0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_795_06 : ~halts (TM_from_str "1RB---_1LC1LB_0LA1LD_1LE0RG_1RF0LB_1RD0RG_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RB_0RA1RD_1RE0LG_1LF0RB_1LD0LG_1LB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_795_07 : ~halts (TM_from_str "1RB---_1LC1LB_0LA1LD_1LE0RG_1RF0LB_1RF0RG_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RB_0RA1RD_1RE0LG_1LF0RB_1LF0LG_1LB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_795_08 : ~halts (TM_from_str "1RB---_1LC1LB_0LA1LD_1LE1LF_0RD0LB_1RF0RG_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RB_0RA1RD_1RE1RF_0LD0RB_1LF0LG_1LB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=- *)
Lemma sbc7_795_09 : ~halts (TM_from_str "1RB---_1LC1LB_0LA1LD_1LE1LF_1RF0LB_1RF0RG_1RB1RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RB_0RA1RD_1RE1RF_1LF0RB_1LF0LG_1LB1LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat G B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_795_10 : ~halts (TM_from_str "1RB---_1LC1LB_0LD1LA_0RE0LF_1LF0RF_0LG0RF_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RB_0RD1RA_0LE0RF_1RF0LF_0RG0LF_1LD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_795_11 : ~halts (TM_from_str "1RB---_1LC1LB_0LD1LA_0RE0LF_1LF0RF_0LG1LD_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RB_0RD1RA_0LE0RF_1RF0LF_0RG1RD_1LD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_795_12 : ~halts (TM_from_str "1RB---_1LC1LB_0LD1LA_0RE0LF_1LF1LG_0LG0RG_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RB_0RD1RA_0LE0RF_1RF1RG_0RG0LG_1LD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D G D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_795_13 : ~halts (TM_from_str "1RB---_1LC1LB_0LD1LA_0RE0LF_1LF1RD_0LG0RG_1RD1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RB_0RD1RA_0LE0RF_1RF1LD_0RG0LG_1LD1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=1111 d1=1011 d1a=- *)
Lemma sbc7_795_14 : ~halts (TM_from_str "1RB---_1LC1LB_0LD1LA_1LE0RF_1RD0LB_0RG1RG_0RA0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1RB_0RD1RA_1RE0LF_1LD0RB_0LG1LG_0LA0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G C B (@nil Sym) (@nil Sym) [0] (@nil Sym) [1;1;1;1] [1;0;1;1] [1;0;1;0] (@nil Sym) [1;1;1] 15000%N. Qed.
