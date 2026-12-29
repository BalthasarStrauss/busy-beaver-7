(* SBC7_3991.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 3991) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3991_00 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0RC_0LE0RC_1RC0LG_1LB1LD_0LF---") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA0LC_0RE0LC_1LC0RG_1RB1RD_0RF---")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3991_01 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0RD_1RE0LC_1RC0RG_1LA0LA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_3991_02 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0RD_1RE0LC_1RC0RG_1LA0LF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F G D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;0;0] [0;1;0;1] [0;1;0;1] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3991_03 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0RD_1RE0LC_1RC0RG_1RB0LA_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3991_04 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0RD_1RE0LC_1RC0RG_1RB0LC_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_3991_05 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA0RD_1RE0LC_1RC0RG_1RB0LF_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;0] [1;0;1;0] [1;0;1;0] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011101 d1=111101 d1a=11 *)
Lemma sbc7_3991_06 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LA_1RB0RE_1LF0RC_0LG---_1LB0RF") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RA_1LB0LE_1RF0LC_0RG---_1RB0LF")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=011101 d1=111101 d1a=11 *)
Lemma sbc7_3991_07 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LA_1RB0RE_1LF0RC_0LG---_1LB1LB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RA_1LB0LE_1RF0LC_0RG---_1RB1RB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat E F B (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;1;1;1;0;1] [1;1;1;1;0;1] [0;0;1;0;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3991_08 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LB_---0RE_1RB1LA_0LG0RA_0RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RB_---0LE_1LB1RA_0RG0LA_0LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3991_09 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LB_---0RE_1RB1LA_0LG0RE_0RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RB_---0LE_1LB1RA_0RG0LE_0LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3991_10 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LB_---0RE_1RB1LA_0LG1LC_0RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RB_---0LE_1LB1RA_0RG1RC_0LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3991_11 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LB_---0RE_1RB1LA_0LG1RF_0RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RB_---0LE_1LB1RA_0RG1LF_0LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3991_12 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LB_---0RE_1RB1LA_1LG1LC_0RF1RA") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RB_---0LE_1LB1RA_1RG1RC_0LF1LA")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3991_13 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LB_---0RE_1RB1LE_0LG0RE_0RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RB_---0LE_1LB1RE_0RG0LE_0LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_3991_14 : ~halts (TM_from_str "1RB0LF_1LC0RD_1LA1LB_---0RE_1RB1LE_0LG0RG_0RB1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RF_1RC0LD_1RA1RB_---0LE_1LB1RE_0RG0LG_0LB1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;1;1] [0;1;0;1] [1;1;1] [0;1] 15000%N. Qed.
