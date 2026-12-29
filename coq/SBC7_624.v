(* SBC7_624.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 624) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_624_00 : ~halts (TM_from_str "1RB---_1LC0RB_0RD1LA_0RE1RD_1LE1LF_0LB0LG_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0LD1RA_0LE1LD_1RE1RF_0RB0RG_1RF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=011101 d1=111101 d1a=1 *)
Lemma sbc7_624_01 : ~halts (TM_from_str "1RB---_1LC0RB_0RE1RD_0LG0LB_0LA1RF_1LG1RC_1LE1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0LE1LD_0RG0RB_0RA1LF_1RG1LC_1RE1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat F G D (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [1;0;1;1;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_624_02 : ~halts (TM_from_str "1RB---_1LC0RB_0RF0LD_1LE---_1RB0LG_1LD1RB_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0LF0RD_1RE---_1LB0RG_1RD1LB_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_624_03 : ~halts (TM_from_str "1RB---_1LC0RB_0RF0LD_1LE1LA_0RD0LG_1LD1RB_0LC1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0LF0RD_1RE1RA_0LD0RG_1RD1LB_0RC1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_624_04 : ~halts (TM_from_str "1RB---_1LC0RB_0RF0LD_1LE1RG_1LB1LC_0LA1RD_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_624_05 : ~halts (TM_from_str "1RB---_1LC0RB_0RF0LD_1LE1RG_1LB1LC_0RA1RD_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011110 d1=001110 d1a=- *)
Lemma sbc7_624_06 : ~halts (TM_from_str "1RB---_1LC0RB_0RF0LD_1LE1RG_1LB1LC_1LE1RD_0RC1RA") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E B G (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;1;1;1;0] [0;0;1;1;1;0] [1;0;1;1;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1011 d1a=101 *)
Lemma sbc7_624_07 : ~halts (TM_from_str "1RB---_1LC0RB_0RF1LD_0LE0RG_1RC1RE_1RA1RD_1LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;0;1;1] [1;0;1;0] [1;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_624_08 : ~halts (TM_from_str "1RB---_1LC0RB_0RG0LD_0LE1LD_1LF1LA_0LC0RD_1RB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_0LG0RD_0RE1RD_1RF1RA_0RC0LD_1LB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat B C F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;0;0;1;0;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=01 d1=11 d1a=1 *)
Lemma sbc7_624_09 : ~halts (TM_from_str "1RB---_1LC0RB_1LG1LD_1RE0LA_1LB0RF_0RD0LG_0LC0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_1RG1RD_1LE0RA_1RB0LF_0LD0RG_0RC0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1] [1;1] [0;0] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_624_10 : ~halts (TM_from_str "1RB---_1LC0RB_1RC0LD_1LE0RA_1LF0LG_1RG0LD_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_1LC0RD_1RE0LA_1RF0RG_1LG0RD_0RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_624_11 : ~halts (TM_from_str "1RB---_1LC0RB_1RE0LD_1LE1RG_1RB0LF_1LD0RA_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_1LE0RD_1RE1LG_1LB0RF_1RD0LA_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_624_12 : ~halts (TM_from_str "1RB---_1LC0RB_1RE0LD_1RA0LG_0LF1RF_0RD0RA_0LC1RB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_624_13 : ~halts (TM_from_str "1RB---_1LC0RB_1RF0LD_1LE0RA_1LF0LG_1RB0LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_1LF0RD_1RE0LA_1RF0RG_1LB0RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_624_14 : ~halts (TM_from_str "1RB---_1LC0RB_1RF0LD_1LE0RA_1LF0LG_1RG0LD_0LF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC0LB_1LF0RD_1RE0LA_1RF0RG_1LG0RD_0RF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.
