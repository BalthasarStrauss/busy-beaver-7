(* SBC7_2810.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2810) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2810_00 : ~halts (TM_from_str "1RB0LD_1LC1RG_0LF0RD_0RB1RE_0LA---_1RD0LD_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2810_01 : ~halts (TM_from_str "1RB0LD_1LC1RG_0LF0RD_0RG0LE_0LC---_1RG1LB_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LG_0RF0LD_0LG0RE_0RC---_1LG1RB_0LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2810_02 : ~halts (TM_from_str "1RB0LD_1LC1RG_0LF1RA_0RG0LE_0LF---_1RG1LB_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LG_0RF1LA_0LG0RE_0RF---_1LG1RB_0LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2810_03 : ~halts (TM_from_str "1RB0LD_1LC1RG_0LF1RA_1RF0RE_0RB0LC_1RE0LE_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2810_04 : ~halts (TM_from_str "1RB0LD_1LC1RG_0LF1RD_0RG0LE_---0LC_1RG1LB_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LG_0RF1LD_0LG0RE_---0RC_1LG1RB_0LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2810_05 : ~halts (TM_from_str "1RB0LD_1LC1RG_0RE0RD_0RB1RC_1LE0LF_1LA---_1LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2810_06 : ~halts (TM_from_str "1RB0LD_1LC1RG_0RE0RD_0RB1RC_1LE0LF_1LA---_1LC1RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2810_07 : ~halts (TM_from_str "1RB0LD_1LC1RG_0RE0RD_0RB1RC_1LF0LF_1LA---_1LC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_2810_08 : ~halts (TM_from_str "1RB0LD_1LC1RG_1LD0LB_1LE0RG_0RF0RA_---0LG_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=0010 d1a=- *)
Lemma sbc7_2810_09 : ~halts (TM_from_str "1RB0LD_1LC1RG_1LD0LB_1LE0RG_1RF0RA_---0LE_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1;0] [0;0;1;0] [1;0;1;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2810_10 : ~halts (TM_from_str "1RB0LD_1LC1RG_1LD0RD_0LF1LE_0RC---_1RE1LG_1LB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LG_1RD0LD_0RF1RE_0LC---_1LE1RG_1RB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_2810_11 : ~halts (TM_from_str "1RB0LD_1LC1RG_1LF0RA_1LE1LC_0LC1LD_1RC---_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LG_1RF0LA_1RE1RC_0RC1RD_1LC---_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_2810_12 : ~halts (TM_from_str "1RB0LD_1LC1RG_1LF0RA_1LE1LC_1LB1LD_1RG---_1RA0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LG_1RF0LA_1RE1RC_1RB1RD_1LG---_1LA0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2810_13 : ~halts (TM_from_str "1RB0LD_1LC1RG_1RA1LC_0RB0RE_1LF0RB_0LC---_1RF1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;1;1;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110 d1=010 d1a=- *)
Lemma sbc7_2810_14 : ~halts (TM_from_str "1RB0LD_1LC1RG_1RB1RD_1LF1LE_---0RA_1LB1LD_1RA0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LG_1LB1LD_1RF1RE_---0LA_1RB1RD_1LA0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.
