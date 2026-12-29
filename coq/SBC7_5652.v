(* SBC7_5652.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 5652) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=011101 d1a=01 *)
Lemma sbc7_5652_00 : ~halts (TM_from_str "1RB0RD_1LC1RC_1LD0LB_1RE0LF_1RG0RA_0LB0RD_---1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LC_1RD0RB_1LE0RF_1LG0LA_0RB0LD_---1RD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;1;1;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=001101 d1=011101 d1a=01 *)
Lemma sbc7_5652_01 : ~halts (TM_from_str "1RB0RD_1LC1RC_1LD0LB_1RE0RF_0LG0RA_---1LE_0LB0RD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LC_1RD0RB_1LE0LF_0RG0LA_---1RE_0RB0LD")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A B C (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;1;1;0;1] [0;1;1;1;0;1] [0;1;0;0;1;0] [0;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=4 d0=000011 d1=111011 d1a=111 *)
Lemma sbc7_5652_02 : ~halts (TM_from_str "1RB0RD_1LC1RC_1LE0RA_1LB1LA_1LF0LG_1LA0LD_---0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LC_1RE0LA_1RB1RA_1RF0RG_1RA0RD_---0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 4%nat A E A (@nil Sym) (@nil Sym) [0;1;1] (@nil Sym) [0;0;0;0;1;1] [1;1;1;0;1;1] [0;1;1;0;1;1] [1;1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5652_03 : ~halts (TM_from_str "1RB0RD_1LC1RC_1LE0RD_0RF0LC_1RF0LE_1LA0RG_1RC---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat E F C (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;1;0] [1;0;1;0] [1;0;1;0] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5652_04 : ~halts (TM_from_str "1RB0RD_1LC1RC_1RD1LC_0RF1LE_1RF0LC_---1RG_0RA0LF") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5652_05 : ~halts (TM_from_str "1RB0RD_1LC1RC_1RD1LC_0RF1LE_1RF0LC_---1RG_0RA0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D G (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1110 d1=0110 d1a=- *)
Lemma sbc7_5652_06 : ~halts (TM_from_str "1RB0RD_1LC1RC_1RF0RD_1LF1LE_0RA1LG_0LE0RF_---0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat F F B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;1;0] [0;1;1;0] [1;0;1;0] (@nil Sym) [1;0] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5652_07 : ~halts (TM_from_str "1RB0RD_1LC1RD_0LE0RA_0RB1LC_1RD1LF_0LG---_1LB0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0LD_1RC1LD_0RE0LA_0LB1RC_1LD1RF_0RG---_1RB0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 5%nat B C F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5652_08 : ~halts (TM_from_str "1RB0RD_1LC1RD_0LE1LA_0RG0LC_1RF1LC_0RB---_1RE0RF") c0.
Proof. solve_sbc7_vm 5000%N 5%nat E F D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_5652_09 : ~halts (TM_from_str "1RB0RD_1LC1RD_0LF0LD_0RE0LD_1RC1RG_1RD1LC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1100 d1=1101 d1a=1101 *)
Lemma sbc7_5652_10 : ~halts (TM_from_str "1RB0RD_1LC1RD_0LF0LD_0RE1RC_1RC1RG_1RD1LC_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;0] [1;1;0;1] [1;0;1;0] [1;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_5652_11 : ~halts (TM_from_str "1RB0RD_1LC1RD_0RA0LC_0RE0LF_1LF1RC_0LG---_1RD0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat G D C (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_5652_12 : ~halts (TM_from_str "1RB0RD_1LC1RD_1LA0LB_0RE0RA_0RF0LB_0RG1RC_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_5652_13 : ~halts (TM_from_str "1RB0RD_1LC1RD_1LA0LB_0RE0RA_0RF0LB_0RG1RC_1LD---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=000011 d1=011011 d1a=011 *)
Lemma sbc7_5652_14 : ~halts (TM_from_str "1RB0RD_1LC1RD_1LA0LB_0RE0RA_0RF0LB_1LC1RG_1LA---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A E (@nil Sym) (@nil Sym) [0;1;0] (@nil Sym) [0;0;0;0;1;1] [0;1;1;0;1;1] [0;1;0;0;1;0] [0;1;1] [0;1;1] 15000%N. Qed.
