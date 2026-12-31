(* SBC7_10807.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10807) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10807_00 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD1RF_1LE0RA_1RD0LF_1LE0LF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10807_01 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD1RG_1LE0RA_1RD0LF_1LE0LD_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10807_02 : ~halts (TM_from_str "1RB1RC_0LA0RG_1RD1RG_1LE0RA_1RD0LF_1LE0LF_0RD---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E D B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=001 d1=111 d1a=11 *)
Lemma sbc7_10807_03 : ~halts (TM_from_str "1RB1RC_0LA1LB_1RD0LC_1LE1RF_0RA1LA_0RD0RG_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 2%nat B D G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;0;1] [1;1;1] [1;1;1] [1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10807_04 : ~halts (TM_from_str "1RB1RC_0LA1LC_0RD0LE_0LE0RF_1RF1LA_0RG---_1LA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10807_05 : ~halts (TM_from_str "1RB1RC_0LA1LC_0RD0LE_1LE0RB_0LF---_0RB1LG_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_0LD0RE_1RE0LB_0RF---_0LB1RG_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_10807_06 : ~halts (TM_from_str "1RB1RC_0LA1LC_0RD0LE_1LE0RB_0LF---_0RB1LG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_0LD0RE_1RE0LB_0RF---_0LB1RG_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat D G E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10807_07 : ~halts (TM_from_str "1RB1RC_0LA1LC_0RD0LE_1LE0RB_0LF---_0RB1LG_0LC1LF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_0LD0RE_1RE0LB_0RF---_0LB1RG_0RC1RF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10807_08 : ~halts (TM_from_str "1RB1RC_0LA1LC_0RD0LE_1LE0RB_0LF---_1RB1LG_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_0LD0RE_1RE0LB_0RF---_1LB1RG_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10807_09 : ~halts (TM_from_str "1RB1RC_0LA1LC_0RD0LE_1LE0RB_0LF---_1RB1LG_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_0LD0RE_1RE0LB_0RF---_1LB1RG_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10807_10 : ~halts (TM_from_str "1RB1RC_0LA1LC_0RD0LE_1LE0RB_0LF---_1RB1LG_0LC1LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_0LD0RE_1RE0LB_0RF---_1LB1RG_0RC1RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10807_11 : ~halts (TM_from_str "1RB1RC_0LA1LC_0RD0LE_1LE0RB_0LF---_1RC1LG_0LC0RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_0LD0RE_1RE0LB_0RF---_1LC1RG_0RC0LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10807_12 : ~halts (TM_from_str "1RB1RC_0LA1LC_0RD0LE_1LE0RB_0LF---_1RC1LG_0LC0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_0LD0RE_1RE0LB_0RF---_1LC1RG_0RC0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10807_13 : ~halts (TM_from_str "1RB1RC_0LA1LC_0RD0LE_1LE0RB_0LF---_1RC1LG_0LC0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_0LD0RE_1RE0LB_0RF---_1LC1RG_0RC0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_10807_14 : ~halts (TM_from_str "1RB1RC_0LA1LC_0RD0LE_1LE0RB_0LF---_1RC1LG_0LC1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LC_0RA1RC_0LD0RE_1RE0LB_0RF---_1LC1RG_0RC1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
