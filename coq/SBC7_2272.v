(* SBC7_2272.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2272) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=6 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2272_00 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LA1RD_0RA1LA_1RF0LF_1RD0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2272_01 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LA1RD_0RA1LA_1RF1RA_1RD0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2272_02 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LA1RD_0RA1LA_1RF1RB_1RC0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2272_03 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LA1RD_0RA1LA_1RF1RB_1RD0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2272_04 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LA1RD_0RA1LA_1RF1RF_1RD0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2272_05 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LA1RD_0RA1RC_1RF1LB_0RG0RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 7%nat A B F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2272_06 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LD0LC_1RB0LF_1RB0RE_1LG---_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_1RD0RC_1LB0RF_1LB0LE_1RG---_1RB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2272_07 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LD0LC_1RE0LF_1RB0RE_1LG---_1LB1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_1RD0RC_1LE0RF_1LB0LE_1RG---_1RB1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=010100 d1=110100 d1a=1 *)
Lemma sbc7_2272_08 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LD1LD_1LA0LC_1RD0RF_1RE1RG_0RB---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat A B E (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;1;0;1;0;0] [1;1;0;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_2272_09 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LD1RD_1LA1LA_0RB0RF_1RG1RD_---0RD") c0.
Proof. solve_sbc7_vm 5000%N 4%nat A B G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2272_10 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LE1RD_---0LA_1RF0LB_1LA0RG_1RF0RE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_1RE1LD_---0RA_1LF0RB_1RA0LG_1LF0LE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2272_11 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LE1RD_---0LA_1RF0LB_1LA0RG_1RF0RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_1RE1LD_---0RA_1LF0RB_1RA0LG_1LF0LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat G C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2272_12 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LE1RD_---0LA_1RF0LB_1LG0RF_1RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_1RE1LD_---0RA_1LF0RB_1RG0LF_1LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2272_13 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LE1RD_---0LA_1RF0LB_1RG0RF_1LA0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_1RE1LD_---0RA_1LF0RB_1LG0LF_1RA0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat F C B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2272_14 : ~halts (TM_from_str "1RB0LC_1LC0RE_1LF0LD_1LA---_1RB0RE_1LG1RA_1LD0RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RC0LE_1RF0RD_1RA---_1LB0LE_1RG1LA_1RD0LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [0;1;0;1] [0;1] [0;1] 15000%N. Qed.
