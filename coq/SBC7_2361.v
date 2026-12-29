(* SBC7_2361.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2361) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2361_00 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LA1LD_---1RF_0LC0RG_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0LA_1RA1RD_---1LF_0RC0LG_1RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_2361_01 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LA1LD_---1RF_0LC1RG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0LA_1RA1RD_---1LF_0RC1LG_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_2361_02 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LA1LD_---1RF_0LC1RG_1LD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0LA_1RA1RD_---1LF_0RC1LG_1RD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_2361_03 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LA1LD_---1RF_0LC1RG_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0LA_1RA1RD_---1LF_0RC1LG_1LD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_2361_04 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LA1LD_---1RF_0LC1RG_1RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0LA_1RA1RD_---1LF_0RC1LG_1LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_2361_05 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LA1LD_---1RF_1LF0RG_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0LA_1RA1RD_---1LF_1RF0LG_0RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_2361_06 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LA1LD_---1RF_1LF0RG_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0LA_1RA1RD_---1LF_1RF0LG_0RG1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2361_07 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LA1LD_---1RF_1LF0RG_1LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0LA_1RA1RD_---1LF_1RF0LG_1RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_2361_08 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LA1LD_---1RF_1LF1RG_1LD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0LA_1RA1RD_---1LF_1RF1LG_1RD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_2361_09 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LA1LD_---1RF_1LF1RG_1RD0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0LA_1RA1RD_---1LF_1RF1LG_1LD0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2361_10 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LB0LD_0RF0LB_1LB1RG_0LC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2361_11 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LB0LD_0RF0LB_1RA0RG_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2361_12 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LB0LD_0RF0LB_1RG0RA_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2361_13 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LB0LD_0RF0LB_1RG0RA_---0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2361_14 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1RE1LA_0RC1LF_1RC0LG_1LF---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
