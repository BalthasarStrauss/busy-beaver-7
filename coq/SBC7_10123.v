(* SBC7_10123.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10123) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10123_00 : ~halts (TM_from_str "1RB1LG_0LB0RC_1LD0RA_0LE1LF_1RC0RD_1LG---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RB0LC_1RD0LA_0RE1RF_1LC0LD_1RG---_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10123_01 : ~halts (TM_from_str "1RB1LG_0LB0RC_1LD0RA_0LE1LF_1RC1RC_1LG---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RB0LC_1RD0LA_0RE1RF_1LC1LC_1RG---_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10123_02 : ~halts (TM_from_str "1RB1LG_0LB0RC_1LD0RA_0LE1LF_1RD1RC_1LG---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RB0LC_1RD0LA_0RE1RF_1LD1LC_1RG---_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_10123_03 : ~halts (TM_from_str "1RB1LG_0LB0RC_1LD0RA_1LE1LF_1LF1LF_1LG---_1RB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RB0LC_1RD0LA_1RE1RF_1RF1RF_1RG---_1LB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat C F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_10123_04 : ~halts (TM_from_str "1RB1LG_0LB1LC_0RD0LF_0LE1RD_1LA0RF_1RC0LE_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RB1RC_0LD0RF_0RE1LD_1RA0LF_1LC0RE_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat C F A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=10 d1=11 d1a=11 *)
Lemma sbc7_10123_05 : ~halts (TM_from_str "1RB1LG_0LB1LC_1RD1RG_1RF0LE_---1LD_0RA1LF_1RC0RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat F G C (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10123_06 : ~halts (TM_from_str "1RB1LG_0LB1RC_0LD---_1LF1RE_0RD0LF_0LA0RA_0LE1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RB1LC_0RD---_1RF1LE_0LD0RF_0RA0LA_0RE1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=0101 d1a=- *)
Lemma sbc7_10123_07 : ~halts (TM_from_str "1RB1LG_0LB1RC_0RD---_1LE1RA_0RE1LF_0LA0RB_0LE0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [0;1;0;1] [1;0;1;0] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10123_08 : ~halts (TM_from_str "1RB1LG_0LB1RC_0RD0LD_1LE1RF_0LF---_0RG1RG_0LA0RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_10123_09 : ~halts (TM_from_str "1RB1LG_0LB1RC_1RD---_1LE0RA_0LA0LF_1RA1LE_1RE1RG") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0000 d1=0001 d1a=01 *)
Lemma sbc7_10123_10 : ~halts (TM_from_str "1RB1LG_0LB1RC_1RD---_1RE0LF_1LD1RA_1LE0LD_1RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RB1LC_1LD---_1LE0RF_1RD1LA_1RE0RD_1LE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;0;0] [0;0;0;1] [1;1;1;1] [0;1] [0;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10123_11 : ~halts (TM_from_str "1RB1LG_0LC---_---1RD_0RE0LF_1LF0RF_0LA1RB_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_---1LD_0LE0RF_1RF0LF_0RA1LB_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_10123_12 : ~halts (TM_from_str "1RB1LG_0LC---_---1RD_0RE0LF_1LF1RD_0LA0RA_0LD1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_---1LD_0LE0RF_1RF1LD_0RA0LA_0RD1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D A D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10123_13 : ~halts (TM_from_str "1RB1LG_0LC---_---1RD_0RE0LF_1LF1RD_0LA0RA_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RG_0RC---_---1LD_0LE0RF_1RF1LD_0RA0LA_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E F G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10123_14 : ~halts (TM_from_str "1RB1LG_0LC---_0LA0LD_1RE1LD_1RF0RG_1RA0RE_0LD1RC") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D E G (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [0] 15000%N. Qed.
