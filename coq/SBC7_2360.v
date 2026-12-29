(* SBC7_2360.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2360) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=7 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_2360_00 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_0LF0RB_0RC0LE_1LB1LG_1RE---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat F E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1001 d1a=- *)
Lemma sbc7_2360_01 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_0LG0LE_0RC0LF_1LD---_1RE1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;0;1] [1;0;1;0] (@nil Sym) [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2360_02 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_0RE0LA_0RC1LF_0LG---_1LB1LE") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2360_03 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_0RE0LA_0RC1LF_0LG---_1LB1LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G A E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0011 d1a=001 *)
Lemma sbc7_2360_04 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LA0LD_1RF0RA_0RG0LG_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0LA_1RA0RD_1LF0LA_0LG0RG_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;0;1;1] [0;1;0;1] [0;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=6 d0=0101 d1=0011 d1a=001 *)
Lemma sbc7_2360_05 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LA0LD_1RF0RA_0RG1RC_---1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0LA_1RA0RD_1LF0LA_0LG1LC_---1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 6%nat E D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;0;1;1] [0;1;0;1] [0;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=0110 d1a=01 *)
Lemma sbc7_2360_06 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LA0LD_1RF0RA_1RA0RG_0LB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0LA_1RA0RD_1LF0LA_1LA0LG_0RB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=0110 d1a=01 *)
Lemma sbc7_2360_07 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LA0LD_1RF0RA_1RA1RG_1LD---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0LA_1RA0RD_1LF0LA_1LA1LG_1RD---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0011 d1a=001 *)
Lemma sbc7_2360_08 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LA0LD_1RF0RA_1RG1RC_---0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0LA_1RA0RD_1LF0LA_1LG1LC_---0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;0;1;1] [0;1;0;1] [0;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=0110 d1a=01 *)
Lemma sbc7_2360_09 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LA0LD_1RF0RA_1RG1RC_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0LA_1RA0RD_1LF0LA_1LG1LC_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=0110 d1a=01 *)
Lemma sbc7_2360_10 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LA0LD_1RF0RG_1RA1RC_1LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0LA_1RA0RD_1LF0LG_1LA1LC_1RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0101 d1=0011 d1a=001 *)
Lemma sbc7_2360_11 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LA0LD_1RF0RG_1RA1RC_1RB---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0LA_1RA0RD_1LF0LG_1LA1LC_1LB---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;1] [0;0;1;1] [0;1;0;1] [0;0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1010 d1=0110 d1a=01 *)
Lemma sbc7_2360_12 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LA0LD_1RF1RG_1RA1RC_0LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0LA_1RA0RD_1LF1LG_1LA1LC_0RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [0;1;1;0] [1;0;1;0] [0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_2360_13 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LA1LD_---1RF_0LC0RG_0LB1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0LA_1RA1RD_---1LF_0RC0LG_0RB1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F D A (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1] [1;1;1;1] [1;0;1;0] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1101 d1=1111 d1a=111 *)
Lemma sbc7_2360_14 : ~halts (TM_from_str "1RB0LC_1RC0RE_1LD0RA_1LA1LD_---1RF_0LC0RG_0LG1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1LC0LE_1RD0LA_1RA1RD_---1LF_0RC0LG_0RG1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;1;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.
