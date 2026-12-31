(* SBC7_10680.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 10680) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_10680_00 : ~halts (TM_from_str "1RB1RB_1LC0RE_0LA0LD_1RE0RG_1RF1RA_1LE1RD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_10680_01 : ~halts (TM_from_str "1RB1RB_1LC0RE_0LA0LD_1RE0RG_1RF1RA_1RB1RD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=101111 d1=111111 d1a=11 *)
Lemma sbc7_10680_02 : ~halts (TM_from_str "1RB1RB_1LC0RE_0LA0LD_1RE0RG_1RF1RA_1RC1RD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;1;1;1] [1;1;1;1;1;1] [1;0;1;0;1;0] [1;1] [1;1;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011 d1=010 d1a=- *)
Lemma sbc7_10680_03 : ~halts (TM_from_str "1RB1RB_1LC0RE_0LD0LC_1RE0LB_1RF---_0RG0RD_1RA0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;1] [0;1;0] [1;0;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=011 d1=010 d1a=- *)
Lemma sbc7_10680_04 : ~halts (TM_from_str "1RB1RB_1LC0RE_0LD0LC_1RE0LB_1RF---_0RG0RD_1RA1RE") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C G F (@nil Sym) (@nil Sym) [0] (@nil Sym) [0;1;1] [0;1;0] [1;0;0] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=10 d1=11 d1a=11 *)
Lemma sbc7_10680_05 : ~halts (TM_from_str "1RB1RB_1LC0RE_0LE0LD_0RC0LC_1RF1RB_1RG---_1RA1LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_10680_06 : ~halts (TM_from_str "1RB1RB_1LC0RE_0LE0LD_1RE0LA_1RF0LB_0RB1RG_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=11 d1a=11 *)
Lemma sbc7_10680_07 : ~halts (TM_from_str "1RB1RB_1LC0RE_0LE0LD_1RE0LG_1RF1RB_1RA1LF_---0LC") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_10680_08 : ~halts (TM_from_str "1RB1RB_1LC0RE_0LG0LD_1RE0LA_0RF0RC_0RB1RA_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D E A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;0] [1;1;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=000101 d1=101101 d1a=101 *)
Lemma sbc7_10680_09 : ~halts (TM_from_str "1RB1RB_1LC0RE_0RA0LD_1LB0LF_0RF1RA_1RG0LB_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LE_0LA0RD_1RB0RF_0LF1LA_1LG0RB_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat E B F (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;1;0;1] [1;0;1;1;0;1] [0;1;1;0;1;1] [1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=010001 d1=011011 d1a=01101 *)
Lemma sbc7_10680_10 : ~halts (TM_from_str "1RB1RB_1LC0RE_0RA0LD_1LB0LF_0RF1RA_1RG0LG_1LC---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LE_0LA0RD_1RB0RF_0LF1LA_1LG0RG_1RC---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat A D F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [0;1;0;0;0;1] [0;1;1;0;1;1] [1;0;1;1;0;1] [0;1;1;0;1] [0;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=10 d1=11 d1a=11 *)
Lemma sbc7_10680_11 : ~halts (TM_from_str "1RB1RB_1LC0RE_0RA0LD_1RE0LG_1RF0LC_1RA1LF_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 4%nat F B E (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0] [1;1] [1;1] [1;1] [0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=6 d0=110 d1=010 d1a=- *)
Lemma sbc7_10680_12 : ~halts (TM_from_str "1RB1RB_1LC0RE_0RD0LC_1LE1RF_1LB0RD_1RG1RE_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 6%nat B E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;1;0] [0;1;0] [1;1;1] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10680_13 : ~halts (TM_from_str "1RB1RB_1LC0RE_1LA0LD_0LC0LF_1RA0RD_1LG0RD_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LE_1RA0RD_0RC0RF_1LA0LD_1RG0LD_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001100 d1=101100 d1a=1 *)
Lemma sbc7_10680_14 : ~halts (TM_from_str "1RB1RB_1LC0RE_1LA0LD_0LC0LF_1RA0RD_1LG1LA_---0LA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LB_1RC0LE_1RA0RD_0RC0RF_1LA0LD_1RG1RA_---0RA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat B C G (@nil Sym) (@nil Sym) [1;1;0] (@nil Sym) [0;0;1;1;0;0] [1;0;1;1;0;0] [1;1;0;1;1;0] [1] [1;0;0] 15000%N. Qed.
