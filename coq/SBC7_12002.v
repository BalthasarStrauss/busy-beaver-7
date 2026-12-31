(* SBC7_12002.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 12002) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_12002_00 : ~halts (TM_from_str "1RB1RF_1LC0RA_---0LD_0LE1LD_1RE1RF_0RG0RB_0LG1RB") c0.
Proof. solve_sbc7_vm 5000%N 2%nat D F A (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12002_01 : ~halts (TM_from_str "1RB1RF_1LC0RA_---0LD_1LE1LE_1LA0LG_0LD1RB_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_---0RD_1RE1RE_1RA0RG_0RD1LB_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12002_02 : ~halts (TM_from_str "1RB1RF_1LC0RA_---0LD_1LE1LF_1LA0LE_0LG0LC_0RE0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_---0RD_1RE1RF_1RA0RE_0RG0RC_0LE0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_12002_03 : ~halts (TM_from_str "1RB1RF_1LC0RA_---0LD_1LE1LG_0LF0LG_0RG0LC_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_---0RD_1RE1RG_0RF0RG_0LG0RC_1RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B E A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12002_04 : ~halts (TM_from_str "1RB1RF_1LC0RA_---0LD_1LE1LG_1LA0LG_0RE0LC_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_---0RD_1RE1RG_1RA0RG_0LE0RC_1RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12002_05 : ~halts (TM_from_str "1RB1RF_1LC0RA_---0LD_1LE1LG_1LA0LG_0RG0LC_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_---0RD_1RE1RG_1RA0RG_0LG0RC_1RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=0101 d1a=- *)
Lemma sbc7_12002_06 : ~halts (TM_from_str "1RB1RF_1LC0RA_---0LD_1LE1LG_1LA0RC_1RF1LC_0RB0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_---0RD_1RE1RG_1RA0LC_1LF1RC_0LB0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [0;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12002_07 : ~halts (TM_from_str "1RB1RF_1LC0RA_---0LD_1LE1LG_1LA0RG_0LE0LC_0RE1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_---0RD_1RE1RG_1RA0LG_0RE0RC_0LE1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_12002_08 : ~halts (TM_from_str "1RB1RF_1LC0RA_---0LD_1LE1LG_1LF0LG_0RG0LC_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_---0RD_1RE1RG_1RF0RG_0LG0RC_1RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=011 d1=111 d1a=- *)
Lemma sbc7_12002_09 : ~halts (TM_from_str "1RB1RF_1LC0RA_---1LD_0LE1LG_1RA1RE_0RE1RB_0LC1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A B (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12002_10 : ~halts (TM_from_str "1RB1RF_1LC0RA_---1RD_1RB1LE_1LD0LE_0LE0RG_1RA0RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12002_11 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LA0LD_1LE0RA_1LA0LG_0LB1LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_0RA0RD_1RE0LA_1RA0RG_0RB1RC_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12002_12 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LA0LD_1LE0RA_1LA0LG_0LD1LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_0RA0RD_1RE0LA_1RA0RG_0RD1RC_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12002_13 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LA0LD_1LE1RC_1LA0LG_0LB1LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_0RA0RD_1RE1LC_1RA0RG_0RB1RC_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_12002_14 : ~halts (TM_from_str "1RB1RF_1LC0RA_0LA0LD_1LE1RF_1LA0LG_0LB1LC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LF_1RC0LA_0RA0RD_1RE1LF_1RA0RG_0RB1RC_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat B C E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
