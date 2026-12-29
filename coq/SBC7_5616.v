(* SBC7_5616.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5616) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_5616_00 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LF1LA_0RE1RB_1RF1LG_1LE0LC_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1RF1RA_0LE1LB_1LF1RG_1RE0RC_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D C G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011111 d1=111111 d1a=111 *)
Lemma sbc7_5616_01 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LF1LA_0RE1RG_1RF1LB_1LE0LC_---0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1RF1RA_0LE1LG_1LF1RB_1RE0RC_---0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D C B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;1;1] [1;1;1;1;1;1] [0;0;1;0;0;1] [1;1;1] [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011011 d1=001011 d1a=- *)
Lemma sbc7_5616_02 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LF1LA_1RE---_0RB0LG_1LG0LC_1RF0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1RF1RA_1LE---_0LB0RG_1RG0RC_1LF0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=011011 d1=001011 d1a=- *)
Lemma sbc7_5616_03 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LF1LA_1RE---_0RB0LG_1LG0LC_1RG0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1RF1RA_1LE---_0LB0RG_1RG0RC_1LG0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101011 d1=001011 d1a=- *)
Lemma sbc7_5616_04 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LF1LA_1RE0LB_0RB---_0LG0LC_0RA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1RF1RA_1LE0RB_0LB---_0RG0RC_0LA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=110101 d1=100101 d1a=1 *)
Lemma sbc7_5616_05 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LF1LA_1RE0LB_0RB---_0LG0LC_1LA1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1RF1RA_1LE0RB_0LB---_0RG0RC_1RA1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A C F (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [1;1;0;1;0;1] [1;0;0;1;0;1] [0;1;0;0;1;0] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=101011 d1=001011 d1a=- *)
Lemma sbc7_5616_06 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LF1LA_1RE0LB_0RB---_0LG0LC_1LE1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1RF1RA_1LE0RB_0LB---_0RG0RC_1RE1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D B C (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [1;0;1;0;1;1] [0;0;1;0;1;1] [0;0;1;0;0;1] (@nil Sym) [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_5616_07 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LG0LD_1LE1LA_1RC1LF_0LC1LB_0RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1RG0RD_1RE1RA_1LC1RF_0RC1RB_0LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;0] [1;1;0;1] [0;1;0;1] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011101 d1=111101 d1a=11 *)
Lemma sbc7_5616_08 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LG1LA_1LE0RC_0LF---_1LB0RE_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1RG1RA_1RE0LC_0RF---_1RB0LE_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011101 d1=111101 d1a=11 *)
Lemma sbc7_5616_09 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LG1LA_1LE0RC_0LF---_1LB0RE_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1RG1RA_1RE0LC_0RF---_1RB0LE_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011101 d1=111101 d1a=11 *)
Lemma sbc7_5616_10 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LG1LA_1LE0RC_0LF---_1LB1LB_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1RG1RA_1RE0LC_0RF---_1RB1RB_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011101 d1=111101 d1a=11 *)
Lemma sbc7_5616_11 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LG1LA_1LE0RC_0LF---_1LB1LB_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1RG1RA_1RE0LC_0RF---_1RB1RB_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011101 d1=111101 d1a=11 *)
Lemma sbc7_5616_12 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LG1LA_1LE0RC_0LF---_1RE1LB_0RC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1RG1RA_1RE0LC_0RF---_1LE1RB_0LC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_5616_13 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LG1RD_1RB1LE_0LC1LF_1LG---_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1RG1LD_1LB1RE_0RC1RF_1RG---_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=0101 d1a=- *)
Lemma sbc7_5616_14 : ~halts (TM_from_str "1RB0RD_1LC0RA_1LG1RD_1RB1LE_0LF1LF_1LG---_1RB0LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC0LA_1RG1LD_1LB1RE_0RF1RF_1RG---_1LB0RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.
