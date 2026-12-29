(* SBC7_840.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 840) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_840_00 : ~halts (TM_from_str "1RB---_1LC1RD_1RE1RD_0LA0RB_1LF1RE_1RE1LG_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_1LE1LD_0RA0LB_1RF1LE_1LE1RG_1RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_840_01 : ~halts (TM_from_str "1RB---_1LC1RD_1RF0LD_1LE0RG_0LC0LB_0RD0RA_1RF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_1LF0RD_1RE0LG_0RC0RB_0LD0LA_1LF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_840_02 : ~halts (TM_from_str "1RB---_1LC1RD_1RF1LD_0LE0RD_1LC0RF_1RG0RA_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_1LF1RD_0RE0LD_1RC0LF_1LG0LA_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_840_03 : ~halts (TM_from_str "1RB---_1LC1RD_1RF1RB_0RE0LF_1RC0RD_0LG0LD_0LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_840_04 : ~halts (TM_from_str "1RB---_1LC1RD_1RF1RB_0RE0LF_1RC0RD_0LG0LD_1LA1LD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G D B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=111100 d1=111111 d1a=- *)
Lemma sbc7_840_05 : ~halts (TM_from_str "1RB---_1LC1RD_1RF1RD_1RC0LE_1LA1LF_1LD0RG_0RD0LF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [1;1;1;1;0;0] [1;1;1;1;1;1] [1;0;0;1;0;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_840_06 : ~halts (TM_from_str "1RB---_1LC1RD_1RG0LD_0LE1LC_1LA0RF_1RF0RB_1LD1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_1LG0RD_0RE1RC_1RA0LF_1LF0LB_1RD1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G C D (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_840_07 : ~halts (TM_from_str "1RB---_1LC1RD_1RG0RB_0RE0RC_1LF0LE_0LG1LF_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_840_08 : ~halts (TM_from_str "1RB---_1LC1RD_1RG0RB_1RE0RC_0LE0LF_0LG1LF_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=001 d1=111 d1a=11 *)
Lemma sbc7_840_09 : ~halts (TM_from_str "1RB---_1LC1RD_1RG0RB_1RE0RC_0LF0LF_0LG1LF_1RA1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001110 d1=111110 d1a=11 *)
Lemma sbc7_840_10 : ~halts (TM_from_str "1RB---_1LC1RD_1RG0RD_0RC0LE_0LF0LD_1LA1LD_1RE0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D F (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;1;1;1;1;0] [0;0;1;0;0;1] [1;1] [0;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_840_11 : ~halts (TM_from_str "1RB---_1LC1RD_1RG1LD_0LE0RD_0LF0RC_1RG1RB_0RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LD_1LG1RD_0RE0LD_0RF0LC_1LG1LB_0LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0101 d1=1111 d1a=111 *)
Lemma sbc7_840_12 : ~halts (TM_from_str "1RB---_1LC1RE_0LA1LD_1LE1LG_1LF0RB_0RE1RF_1LD0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0RA1RD_1RE1RG_1RF0LB_0LE1LF_1RD0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=1 d0=01 d1=11 d1a=1 *)
Lemma sbc7_840_13 : ~halts (TM_from_str "1RB---_1LC1RE_0LC0LD_1LA1LA_1LF0RE_1LG0RB_0LF0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LE_0RC0RD_1RA1RA_1RF0LE_1RG0LB_0RF0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 1%nat E F G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=- *)
Lemma sbc7_840_14 : ~halts (TM_from_str "1RB---_1LC1RE_0LC0LD_1LE1LC_1RF1RG_0LE0RA_0RB1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.
