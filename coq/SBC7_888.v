(* SBC7_888.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 888) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_888_00 : ~halts (TM_from_str "1RB---_1LC1RG_0LF1LD_0RD0RE_0RB0LE_1RE0LE_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_888_01 : ~halts (TM_from_str "1RB---_1LC1RG_0LF1LD_0RD0RE_0RB1LC_1RE0LE_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_888_02 : ~halts (TM_from_str "1RB---_1LC1RG_0LF1RD_0RB1LE_0LF0RD_1RD0LD_0RE1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_888_03 : ~halts (TM_from_str "1RB---_1LC1RG_0LF1RD_1RF0RE_0RB0LC_1RE0LE_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_888_04 : ~halts (TM_from_str "1RB---_1LC1RG_0RA0LD_1LE0LB_1RF0LF_0LC0RF_0LF1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0LA0RD_1RE0RB_1LF0RF_0RC0LF_0RF1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_888_05 : ~halts (TM_from_str "1RB---_1LC1RG_0RA0LD_1LE0RA_1LF0LF_0LC1RB_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0LA0RD_1RE0LA_1RF0RF_0RC1LB_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_888_06 : ~halts (TM_from_str "1RB---_1LC1RG_0RA0LD_1LE0RA_1LF0LF_0LC1RB_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0LA0RD_1RE0LA_1RF0RF_0RC1LB_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_888_07 : ~halts (TM_from_str "1RB---_1LC1RG_0RA0LD_1LE0RF_1LF0LF_0LC1RB_0LD0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0LA0RD_1RE0LF_1RF0RF_0RC1LB_0RD0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_888_08 : ~halts (TM_from_str "1RB---_1LC1RG_0RA0LD_1LE0RF_1LF0LF_0LC1RB_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0LA0RD_1RE0LF_1RF0RF_0RC1LB_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_888_09 : ~halts (TM_from_str "1RB---_1LC1RG_0RA0LD_1LE1LA_1LF0LF_0LC1RB_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0LA0RD_1RE1RA_1RF0RF_0RC1LB_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_888_10 : ~halts (TM_from_str "1RB---_1LC1RG_0RA0LD_1LE1LA_1LF0LF_0LC1RB_0LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0LA0RD_1RE1RA_1RF0RF_0RC1LB_0RG0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_888_11 : ~halts (TM_from_str "1RB---_1LC1RG_0RA0LD_1LE1LA_1LF0LF_0LC1RB_1LG0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LG_0LA0RD_1RE1RA_1RF0RF_0RC1LB_1RG0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_888_12 : ~halts (TM_from_str "1RB---_1LC1RG_0RA1LD_0LE0RC_1LF0RE_0LC0RF_1RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_888_13 : ~halts (TM_from_str "1RB---_1LC1RG_0RB0LD_1RE0LB_1RF1RA_1RG1RF_1LC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D F E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_888_14 : ~halts (TM_from_str "1RB---_1LC1RG_0RC1LD_0LE0RF_1RF0LF_0RB1LC_0RD0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
