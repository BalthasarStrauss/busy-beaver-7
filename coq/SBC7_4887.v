(* SBC7_4887.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 4887) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_4887_00 : ~halts (TM_from_str "1RB0RA_1RC0RF_0RD0RG_0LE---_1LF0LC_1RA1LG_1RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=101100 d1=101101 d1a=- *)
Lemma sbc7_4887_01 : ~halts (TM_from_str "1RB0RA_1RC0RF_0RD0RG_0LE---_1LF0LE_1RA1LG_1RB0LE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat G A B (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [1;0;1;1;0;0] [1;0;1;1;0;1] [1;1;0;1;1;0] (@nil Sym) [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4887_02 : ~halts (TM_from_str "1RB0RA_1RC0RF_0RD1LG_1LE---_1RF0LC_0RA0LC_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4887_03 : ~halts (TM_from_str "1RB0RA_1RC0RF_0RD1LG_1LE---_1RF1LE_0RA0LC_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4887_04 : ~halts (TM_from_str "1RB0RA_1RC0RF_0RD1LG_1LE---_1RF1RC_0RA0LC_1RA1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4887_05 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LC0LD_0LE1RC_1RF1RC_0RA1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4887_06 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LC0LD_1LE1RC_1RA0LD_0RA1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4887_07 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LC0LD_1LE1RC_1RA0LD_0RA1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_4887_08 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LC0LD_1LE1RC_1RA1RC_0RA1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4887_09 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LC0LD_1LE1RD_1RA0LD_0RA1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4887_10 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LC0LD_1LE1RD_1RA0LD_0RA1RG_0LE---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_4887_11 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LC1LD_1RA0LE_1LD1RE_0RA1RG_0LD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=1110 d1a=- *)
Lemma sbc7_4887_12 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD---_0LA0RE_1RB0LF_1LG1RD_1LE0LG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LF_1RD---_0RA0LE_1LB0RF_1RG1LD_1RE0RG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_4887_13 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD---_1LE1LD_1RB0LG_0RA0LF_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LF_1RD---_1RE1RD_1LB0RG_0LA0RF_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B D E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_4887_14 : ~halts (TM_from_str "1RB0RA_1RC0RF_1LD---_1LE1LD_1RB0LG_0RA1RB_0LD1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LA_1LC0LF_1RD---_1RE1RD_1LB0RG_0LA1LB_0RD1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.
