(* SBC7_11327.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11327) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_11327_00 : ~halts (TM_from_str "1RB1RD_1LC0LA_---0RA_1LA0RE_1LF1RE_1LG0LB_1LD0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RA_---0LA_1RA0LE_1RF1LE_1RG0RB_1RD0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E F B (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11327_01 : ~halts (TM_from_str "1RB1RD_1LC0LA_1LA1LD_0RE0LG_0LF0RC_0RB0LC_---1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RA_1RA1RD_0LE0RG_0RF0LC_0LB0RC_---1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11327_02 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RA0LB_0LE---_1RF0RF_1RG1LG_0RC0RE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11327_03 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RA0LB_1LE---_1RG0RF_0RG1RE_0RC1RD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11327_04 : ~halts (TM_from_str "1RB1RD_1LC0LB_1RD0LB_1LC0RE_1RF1RA_1LE0RG_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11327_05 : ~halts (TM_from_str "1RB1RD_1LC0LC_0LD1RC_1RG1LE_0LC0LF_0RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11327_06 : ~halts (TM_from_str "1RB1RD_1LC0LC_1LE0RA_1LB1RB_0LF0LG_1RA1RD_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LD_1RC0RC_1RE0LA_1RB1LB_0RF0RG_1LA1LD_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11327_07 : ~halts (TM_from_str "1RB1RD_1LC0LD_0LD1RB_1RF1LE_0LC0LG_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11327_08 : ~halts (TM_from_str "1RB1RD_1LC0LD_0LD1RB_1RF1LE_0LC1RB_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11327_09 : ~halts (TM_from_str "1RB1RD_1LC0LD_0LD1RC_1RG1LE_0LC0LF_0RA0RG_0RF---") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D G D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11327_10 : ~halts (TM_from_str "1RB1RD_1LC0LD_0LE1RB_1RF1LC_0LD0LC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11327_11 : ~halts (TM_from_str "1RB1RD_1LC0LD_0LE1RB_1RF1LC_0LD0LD_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_11327_12 : ~halts (TM_from_str "1RB1RD_1LC0LD_0LE1RB_1RF1LC_0LD0RC_0RG---_0RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat D F D (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_11327_13 : ~halts (TM_from_str "1RB1RD_1LC0LD_0LE1RB_1RF1LC_0LD0RF_0RG---_0RA0RE") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=011001 d1=001001 d1a=- *)
Lemma sbc7_11327_14 : ~halts (TM_from_str "1RB1RD_1LC0LD_0LE1RB_1RF1LC_0LD0RF_0RG---_0RA1RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat C G A (@nil Sym) (@nil Sym) [1;0;0] (@nil Sym) [0;1;1;0;0;1] [0;0;1;0;0;1] [1;0;0;1;0;0] (@nil Sym) [0;0;1] 15000%N. Qed.
