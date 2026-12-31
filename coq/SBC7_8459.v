(* SBC7_8459.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 8459) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_8459_00 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0RB_1LC0RG_1LF---_0LD0LC_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0LB_1RC0LG_1RF---_0RD0RC_0LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8459_01 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0RB_1RA1RF_1LA1RG_---0LE_0RC0RF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8459_02 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0RB_1RA1RF_1LA1RG_---0RC_0RG0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;1;1;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_8459_03 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0RB_1RE---_1RF0RG_1RG0LC_0RB0LD") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8459_04 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0RC_0RE0RC_1LF0RC_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0LC_0LE0LC_1RF0LC_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8459_05 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0RC_0RE0RE_1LF0RC_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0LC_0LE0LE_1RF0LC_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8459_06 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0RC_0RE1LD_1LF0RC_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0LC_0LE1RD_1RF0LC_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8459_07 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0RC_0RE1RA_1LF0RC_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0LC_0LE1LA_1RF0LC_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_8459_08 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0RC_1LB0RE_1LF0RC_0LG---_0LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0LC_1RB0LE_1RF0LC_0RG---_0RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [0;0;1;0;0;1] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_8459_09 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0RC_1LC0RG_1LF---_0LD0LC_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0LC_1RC0LG_1RF---_0RD0RC_0LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_8459_10 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0RC_1LC0RG_1LF---_0LD0LC_0RB1LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0LC_1RC0LG_1RF---_0RD0RC_0LB1RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D C E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_8459_11 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0RC_1LC0RG_1LF---_0LD0LG_0RB0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0LC_1RC0LG_1RF---_0RD0RG_0LB0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_8459_12 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0RD_0RE0RB_1LF0RC_0LG---_0RB0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0LD_0LE0LB_1RF0LC_0RG---_0LB0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001110 d1=101110 d1a=1 *)
Lemma sbc7_8459_13 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0RD_0RE0RB_1LF0RC_0LG---_1LA0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0LD_0LE0LB_1RF0LC_0RG---_1RA0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;1;1;0] [1;0;1;1;1;0] [0;0;1;0;0;1] [1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_8459_14 : ~halts (TM_from_str "1RB1LE_0LC0RD_1LA0RD_1RC1RD_1LF1LG_0LC0LE_---0LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1RE_0RC0LD_1RA0LD_1LC1LD_1RF1RG_0RC0RE_---0RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat D G E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [0;0] 15000%N. Qed.
