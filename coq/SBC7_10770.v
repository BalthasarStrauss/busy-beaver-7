(* SBC7_10770.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10770) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10770_00 : ~halts (TM_from_str "1RB1RC_0LA0RB_0RD0LE_1LE0RB_0LF---_0RB1LG_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LB_0LD0RE_1RE0LB_0RF---_0LB1RG_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10770_01 : ~halts (TM_from_str "1RB1RC_0LA0RB_0RD0LE_1LE0RB_0LF---_0RB1LG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LB_0LD0RE_1RE0LB_0RF---_0LB1RG_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10770_02 : ~halts (TM_from_str "1RB1RC_0LA0RB_0RD0LE_1LE0RB_0LF---_1RB1LG_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LB_0LD0RE_1RE0LB_0RF---_1LB1RG_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10770_03 : ~halts (TM_from_str "1RB1RC_0LA0RB_0RD0LE_1LE0RB_0LF---_1RB1LG_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LB_0LD0RE_1RE0LB_0RF---_1LB1RG_0RC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10770_04 : ~halts (TM_from_str "1RB1RC_0LA0RB_0RD0LE_1LE0RB_0LF---_1RB1LG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LB_0LD0RE_1RE0LB_0RF---_1LB1RG_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10770_05 : ~halts (TM_from_str "1RB1RC_0LA0RB_0RD0LE_1LE0RB_0LF---_1RC1LG_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LB_0LD0RE_1RE0LB_0RF---_1LC1RG_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10770_06 : ~halts (TM_from_str "1RB1RC_0LA0RB_0RD0LE_1LE0RB_0LF---_1RC1LG_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LB_0LD0RE_1RE0LB_0RF---_1LC1RG_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10770_07 : ~halts (TM_from_str "1RB1RC_0LA0RB_0RD0LE_1LE0RB_0LF---_1RC1LG_0LC1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LB_0LD0RE_1RE0LB_0RF---_1LC1RG_0RC1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10770_08 : ~halts (TM_from_str "1RB1RC_0LA0RB_0RD0LE_1LE0RB_0LF---_1RC1LG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LB_0LD0RE_1RE0LB_0RF---_1LC1RG_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10770_09 : ~halts (TM_from_str "1RB1RC_0LA0RB_0RD0LE_1LE0RB_0LF1RG_0RB1LD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LB_0LD0RE_1RE0LB_0RF1LG_0LB1RD_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10770_10 : ~halts (TM_from_str "1RB1RC_0LA0RB_0RD0LE_1LE0RB_0LF1RG_1RB1LD_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA0LB_0LD0RE_1RE0LB_0RF1LG_1LB1RD_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011101 d1=011001 d1a=- *)
Lemma sbc7_10770_11 : ~halts (TM_from_str "1RB1RC_0LA0RB_0RD0LE_1RE1RF_0LF0RG_1LD1LC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E D A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;1;1;1;0;1] [0;1;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=001101 d1=001001 d1a=- *)
Lemma sbc7_10770_12 : ~halts (TM_from_str "1RB1RC_0LA0RB_1LD---_0LG0RE_1RA0RF_1RD0LD_1LF1RG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D F A (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;0;1;0;0;1] [0;1;0;0;1;0] (@nil Sym) [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10770_13 : ~halts (TM_from_str "1RB1RC_0LA0RB_1RD---_0LE0RA_1LF1RE_0RE0LG_1RA0LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10770_14 : ~halts (TM_from_str "1RB1RC_0LA0RC_0RD---_1LE1RF_0LF0RB_1RG0LG_0RD1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.
