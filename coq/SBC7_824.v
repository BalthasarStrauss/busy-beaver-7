(* SBC7_824.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 824) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_824_00 : ~halts (TM_from_str "1RB---_1LC1RA_0LF1RD_0RE0LC_1LC0RF_1RA0LG_0LD0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001111 d1=001101 d1a=- *)
Lemma sbc7_824_01 : ~halts (TM_from_str "1RB---_1LC1RA_0LF1RD_0RE0LC_1LC0RF_1RA0LG_1LC0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G F A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;1] [0;0;1;1;0;1] [0;0;1;0;0;1] (@nil Sym) [1;1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_824_02 : ~halts (TM_from_str "1RB---_1LC1RA_0LG0LD_1LE0LC_0RF0RE_0LA1RE_1LF1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_0RG0RD_1RE0RC_0LF0LE_0RA1LE_1RF1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1100 d1=1110 d1a=- *)
Lemma sbc7_824_03 : ~halts (TM_from_str "1RB---_1LC1RA_0RB0RD_0RG0LE_0LF1LF_1LD0LF_1RC1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D C G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_824_04 : ~halts (TM_from_str "1RB---_1LC1RA_0RE0RD_0RA1RC_0LF0LC_1LG0RA_0LD0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_824_05 : ~halts (TM_from_str "1RB---_1LC1RA_0RE0RD_0RA1RC_0LF0LF_1LG0RA_0LD0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_824_06 : ~halts (TM_from_str "1RB---_1LC1RA_0RE0RD_0RA1RC_0LF0LG_1LG0RA_0LD0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=010110 d1=010010 d1a=- *)
Lemma sbc7_824_07 : ~halts (TM_from_str "1RB---_1LC1RA_0RE0RD_0RA1RC_0LF0LG_1LG0RG_0LD0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F D A (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;0;1;1;0] [0;1;0;0;1;0] [0;0;1;0;0;1] (@nil Sym) [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_824_08 : ~halts (TM_from_str "1RB---_1LC1RA_0RE0RD_0RF1RC_1RF0LD_0LG1RB_1LE1LG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1110 d1=1111 d1a=11 *)
Lemma sbc7_824_09 : ~halts (TM_from_str "1RB---_1LC1RA_1LF0LD_1RE1LC_0RC0LB_1RF1RG_0RB0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [1;1;1;1] [1;0;1;0] [1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_824_10 : ~halts (TM_from_str "1RB---_1LC1RA_1RE0LD_0RE1RF_1LF1RE_0RG0RD_1LA0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_824_11 : ~halts (TM_from_str "1RB---_1LC1RA_1RE0LD_1LE1LG_1RF0LC_0LB0RC_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1LE0RD_1RE1RG_1LF0RC_0RB0LC_0LF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C G (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_824_12 : ~halts (TM_from_str "1RB---_1LC1RA_1RE0LD_1LE1LG_1RF0LC_1RB0RC_0RF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LA_1LE0RD_1RE1RG_1LF0RC_1LB0LC_0LF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_824_13 : ~halts (TM_from_str "1RB---_1LC1RB_0LA0RD_0RE1RD_1LE1LF_0LB0LG_1LF0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB---_1RC1LB_0RA0LD_0LE1LD_1RE1RF_0RB0RG_1RF0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001010 d1=111010 d1a=11 *)
Lemma sbc7_824_14 : ~halts (TM_from_str "1RB---_1LC1RB_0LA0RD_1LA1LE_0RF1RG_0RB1RE_1LD0LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D B F (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;0;1;0;1;0] [1;1;1;0;1;0] [1;0;0;1;0;0] [1;1] [0;1;0] 15000%N. Qed.
