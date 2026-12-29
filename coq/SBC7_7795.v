(* SBC7_7795.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 7795) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_7795_00 : ~halts (TM_from_str "1RB1LC_1LC0RF_1RF0LD_1LE0RG_1RB0LF_1LD0RA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_1LF0RD_1RE0LG_1LB0RF_1RD0LA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0111 d1a=- *)
Lemma sbc7_7795_01 : ~halts (TM_from_str "1RB1LC_1LC0RF_1RF0LD_1LE1RG_1RB0LF_1LD0RA_---1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_1LF0RD_1RE1LG_1LB0RF_1RD0LA_---1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;1;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=111 *)
Lemma sbc7_7795_02 : ~halts (TM_from_str "1RB1LC_1LC0RF_1RF1LD_1LE---_1RB0LF_1LG0RA_0RC0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_1LF1RD_1RE---_1LB0RF_1RG0LA_0LC0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=111 *)
Lemma sbc7_7795_03 : ~halts (TM_from_str "1RB1LC_1LC0RF_1RF1LD_1LE---_1RB0LF_1LG0RA_1LE0LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_1LF1RD_1RE---_1LB0RF_1RG0LA_1RE0RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=111 *)
Lemma sbc7_7795_04 : ~halts (TM_from_str "1RB1LC_1LC0RF_1RF1LD_1LE0LG_1RB0LF_1LD0RA_1LE---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LF_1LF1RD_1RE0RG_1LB0RF_1RD0LA_1RE---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7795_05 : ~halts (TM_from_str "1RB1LC_1LC0RF_1RF1RD_---0RE_0RB0LG_1RG1LD_1LA0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7795_06 : ~halts (TM_from_str "1RB1LC_1LC0RF_1RF1RD_1LA0RE_0RB0LE_1RD0LG_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B D (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7795_07 : ~halts (TM_from_str "1RB1LC_1LC0RG_---0LD_1LE0LB_1RF1RA_0LE0RA_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_7795_08 : ~halts (TM_from_str "1RB1LC_1LC0RG_---0LD_1LE0LB_1RF1RA_0LE0RA_0RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D G A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7795_09 : ~halts (TM_from_str "1RB1LC_1LC0RG_---0LD_1LE0LD_1RF1RA_0LE0RA_0RF0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_7795_10 : ~halts (TM_from_str "1RB1LC_1LC0RG_---0LD_1LE0LD_1RF1RA_0LE0RA_0RF1RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0100 d1a=- *)
Lemma sbc7_7795_11 : ~halts (TM_from_str "1RB1LC_1LC0RG_0LD1RD_1LA0RE_1RF0LC_0RG0LA_1RD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LG_0RD1LD_1RA0LE_1LF0RC_0LG0RA_1LD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;1;0;0] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=001011 d1a=001 *)
Lemma sbc7_7795_12 : ~halts (TM_from_str "1RB1LC_1LC0RG_0LE1RD_---1LE_0LF0RA_1LA0LE_1RC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RC_1RC0LG_0RE1LD_---1RE_0RF0LA_1RA0RE_1LC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat G F E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;0;1;0;1;1] [0;1;0;0;1;0] [0;0;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7795_13 : ~halts (TM_from_str "1RB1LC_1LC0RG_0RD0LC_1RE0LE_1LA0RF_0RB0LE_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_7795_14 : ~halts (TM_from_str "1RB1LC_1LC0RG_0RD0LC_1RE0LE_1LA0RF_0RB1LC_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
