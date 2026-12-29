(* SBC7_2812.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2812) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2812_00 : ~halts (TM_from_str "1RB0LD_1LC1RG_1RE0RD_0RB1RC_1RF0LG_0LE---_1LC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2812_01 : ~halts (TM_from_str "1RB0LD_1LC1RG_1RE0RD_0RB1RC_1RF0LG_0RB---_1LC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2812_02 : ~halts (TM_from_str "1RB0LD_1LC1RG_1RE0RD_0RB1RC_1RF0LG_0RG---_1LC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2812_03 : ~halts (TM_from_str "1RB0LD_1LC1RG_1RE0RD_0RB1RC_1RF0LG_1LA---_1LC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2812_04 : ~halts (TM_from_str "1RB0LD_1LC1RG_1RE0RD_0RB1RC_1RF0LG_1LB---_1LC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2812_05 : ~halts (TM_from_str "1RB0LD_1LC1RG_1RE0RD_0RB1RC_1RF0LG_1RD---_1LC1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A B C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0011 d1=1111 d1a=11 *)
Lemma sbc7_2812_06 : ~halts (TM_from_str "1RB0LD_1LC1RG_1RE0RD_1RG0RB_---0LF_0LG1LF_1RA1RC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F B C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;1;1] [1;1;1;1] [1;1;1;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1011 d1=1111 d1a=11 *)
Lemma sbc7_2812_07 : ~halts (TM_from_str "1RB0LD_1LC1RG_1RF0LD_1LE1LC_0RD1RA_---1RA_0RE0RC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D A G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] [1;1] [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=2 d0=100 d1=111 d1a=111 *)
Lemma sbc7_2812_08 : ~halts (TM_from_str "1RB0LD_1LC1RG_1RF1LD_1LE1LF_0LB0LD_---0RA_0LF1RG") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1RC1LG_1LF1RD_1RE1RF_0RB0RD_---0LA_0RF1LG")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 2%nat G E F (@nil Sym) (@nil Sym) [1] (@nil Sym) [1;0;0] [1;1;1] [1;1;1] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_2812_09 : ~halts (TM_from_str "1RB0LD_1RC---_0LA0LB_1RG1LE_1LF0RF_0LD1RG_0RE0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_0RA0RB_1LG1RE_1RF0LF_0RD1LG_0LE0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat E E B (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2812_10 : ~halts (TM_from_str "1RB0LD_1RC---_0LA0LF_1LE0RD_0LA1LC_1LA0RG_1RF0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_0RA0RF_1RE0LD_0RA1RC_1RA0LG_1LF0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2812_11 : ~halts (TM_from_str "1RB0LD_1RC---_0LA0LF_1LG1LE_1RF0RD_1LA0RE_0LA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_0RA0RF_1RG1RE_1LF0LD_1RA0LE_0RA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0110 d1=1110 d1a=1 *)
Lemma sbc7_2812_12 : ~halts (TM_from_str "1RB0LD_1RC---_0LA0LF_1LG1LE_1RF0RD_1LA0RE_1RA1LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_0RA0RF_1RG1RE_1LF0LD_1RA0LE_1LA1RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat F A G (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;1;0] [1;1;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2812_13 : ~halts (TM_from_str "1RB0LD_1RC---_0LA0RE_1LE0RE_1RF0LC_1LA1RG_0LC1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_0RA0LE_1RE0LE_1LF0RC_1RA1LG_0RC1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat F A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=7 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_2812_14 : ~halts (TM_from_str "1RB0LD_1RC---_0LA0RE_1LE0RE_1RF0LC_1LA1RG_0LD1RB") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RD_1LC---_0RA0LE_1RE0LE_1LF0RC_1RA1LG_0RD1LB")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 7%nat F A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.
