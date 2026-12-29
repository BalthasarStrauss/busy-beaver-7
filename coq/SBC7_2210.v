(* SBC7_2210.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 2210) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=False T0=5000 bsz=2 d0=011 d1=111 d1a=1 *)
Lemma sbc7_2210_00 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB1RF_---0RE_0RA1RC_0LG1LB_1RE1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E C (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;1;1] [1;1;1] [1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2210_01 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LB1RF_---0RE_0RA1RC_1RG1RD_1RE1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G E C (@nil Sym) (@nil Sym) [1;1;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [1;1;1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1001 d1=1101 d1a=- *)
Lemma sbc7_2210_02 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LD0LG_1RE0LG_1RB0RF_0RB---_1LD1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat G D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;1] [1;1;0;1] [0;1;0;1] (@nil Sym) [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1011 d1=1111 d1a=- *)
Lemma sbc7_2210_03 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LD1LA_1RE0RG_0LD1RF_0RB---_1RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D F (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;1;1] [1;1;1;1] [0;1;0;1] (@nil Sym) [1;1] 15000%N. Qed.

(* SBC7 mir=True T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_2210_04 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LD1LE_1RB0RD_---0LF_1LC0LG_0RF0LC") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB0RC_1RA1LD_1RD1RE_1LB0LD_---0RF_1RC0RG_0LF0RC")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat D C F (@nil Sym) (@nil Sym) [1;1] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;1;1;1] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1101 d1=1111 d1a=1 *)
Lemma sbc7_2210_05 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LD1RC_1RE0RG_0LD1RF_0RB---_1RB0LB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat A E B (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;1;0;1] [1;1;1;1] [1;0;1;0] [1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2210_06 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LD1RG_0RE0LF_1RC0RA_1LE1LD_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1001 d1=1111 d1a=111 *)
Lemma sbc7_2210_07 : ~halts (TM_from_str "1RB0LC_1LA1RD_1LD1RG_0RE0LF_1RC0RA_1LE1RF_1RB---") c0.
Proof. solve_sbc7_vm 5000%N 5%nat D B E (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;0;1] [1;1;1;1] [1;0;1;0] [1;1;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=001011 d1=101011 d1a=1 *)
Lemma sbc7_2210_08 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RA0LE_1LA0RE_1RF0LB_0RG---_1LA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat E F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;1;0;1;1] [1;0;1;0;1;1] [0;0;1;0;0;1] [1] [0;1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0111 d1=1111 d1a=1 *)
Lemma sbc7_2210_09 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RA0LF_1RE---_0RC0RA_0LG1RB_0RA0LC") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C A D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;1;1;1] [1;1;1;1] [0;1;0;1] [1] [1;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1010 d1=1111 d1a=111 *)
Lemma sbc7_2210_10 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RA0LG_1RE---_1RF0RE_0RC0RD_1LA1LC") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C E F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [1;0;1;0] [1;1;1;1] [1;0;1;0] [1;1;1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2210_11 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RA1LA_0LE---_1RF1LE_1LE1RG_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2210_12 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RA1LA_0LE---_1RF1LE_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2210_13 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RC1LA_0LE---_1RF1LE_1RA1RG_1RF0RF") c0.
Proof. solve_sbc7_vm 5000%N 2%nat E F G (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=01 d1=11 d1a=1 *)
Lemma sbc7_2210_14 : ~halts (TM_from_str "1RB0LC_1LA1RD_1RD1LE_1RA0RB_---1LF_1LG0LB_1RB1LG") c0.
Proof. solve_sbc7_vm 5000%N 2%nat G B D (@nil Sym) (@nil Sym) [1] (@nil Sym) [0;1] [1;1] [1;1] [1] [1] 15000%N. Qed.
