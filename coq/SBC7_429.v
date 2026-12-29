(* SBC7_429.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 429) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_429_00 : ~halts (TM_from_str "1RB---_0RC0RD_0LD1RG_1LE1LB_1LF0LE_1RB0LD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_0RD1LG_1RE1RB_1RF0RE_1LB0RD_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_429_01 : ~halts (TM_from_str "1RB---_0RC0RD_0RD1LF_1RE0LC_1LC1RC_0LC1LG_0LD1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_0LD1RF_1LE0RC_1RC1LC_0RC1RG_0RD1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat C C D (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;1;0;1;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_429_02 : ~halts (TM_from_str "1RB---_0RC0RD_1LA0LG_1LE0RC_0LF1RC_0RC1LD_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RA0RG_1RE0LC_0RF1LC_0LC1RD_0LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_429_03 : ~halts (TM_from_str "1RB---_0RC0RD_1LA0LG_1LE0RC_0LF1RC_0RC1LD_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RA0RG_1RE0LC_0RF1LC_0LC1RD_0LF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_429_04 : ~halts (TM_from_str "1RB---_0RC0RD_1LA0LG_1LE0RC_0LF1RC_1RG1LD_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RA0RG_1RE0LC_0RF1LC_1LG1RD_0LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_429_05 : ~halts (TM_from_str "1RB---_0RC0RD_1LA0RB_1LE1RG_0LF1RE_0LA0LG_1RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010011 d1=011011 d1a=011 *)
Lemma sbc7_429_06 : ~halts (TM_from_str "1RB---_0RC0RD_1LA0RB_1LE1RG_0LF1RF_0LA0LG_0RF1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E D C (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;0;0;1;1] [0;1;1;0;1;1] [1;0;0;1;0;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001101 d1=101101 d1a=1 *)
Lemma sbc7_429_07 : ~halts (TM_from_str "1RB---_0RC0RD_1LA0RB_1LE1RG_0LF1RF_0LA0LG_1RB1LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G B G (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;1] [1;0;1;1;0;1] [0;0;1;0;0;1] [1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_429_08 : ~halts (TM_from_str "1RB---_0RC0RD_1LA0RD_1LE1RB_1RF1LG_1LE1RF_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RA0LD_1RE1LB_1LF1RG_1RE1LF_1RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_429_09 : ~halts (TM_from_str "1RB---_0RC0RD_1LA0RD_1LE1RC_1RF1LG_1LE1RF_1LC0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RA0LD_1RE1LC_1LF1RG_1RE1LF_1RC0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat F E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_429_10 : ~halts (TM_from_str "1RB---_0RC0RD_1LA1RG_1LE1RD_1LF0LG_1LC0LE_0RD1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RA1LG_1RE1LD_1RF0RG_1RC0RE_0LD1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_429_11 : ~halts (TM_from_str "1RB---_0RC0RD_1LB0LD_1LE1RG_1LF0LE_1RB0LD_0LG0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RB0RD_1RE1LG_1RF0RE_1LB0RD_0RG0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B F E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_429_12 : ~halts (TM_from_str "1RB---_0RC0RD_1LC1RB_0LG1LE_0LF0LA_0RA1LD_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RC1LB_0RG1RE_0RF0RA_0LA1RD_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_429_13 : ~halts (TM_from_str "1RB---_0RC0RD_1LC1RB_0LG1LE_0LF0LA_0RG1LD_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RC1LB_0RG1RE_0RF0RA_0LG1RD_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_429_14 : ~halts (TM_from_str "1RB---_0RC0RD_1LC1RB_0LG1LE_0LF0LA_1RC1LD_1RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_0LC0LD_1RC1LB_0RG1RE_0RF0RA_1LC1RD_1LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat B G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.
