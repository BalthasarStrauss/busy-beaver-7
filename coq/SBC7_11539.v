(* SBC7_11539.v — 15 machine-checked axiom-free BB(7) SBC7 Binary-Counter Bell proofs (shard 11539) *)
From BusyCoq Require Import SBC7_Base.

(* SBC7 mir=True T0=5000 bsz=3 d0=0100 d1=0101 d1a=0101 *)
Lemma sbc7_11539_00 : ~halts (TM_from_str "1RB1RE_0LC1LC_0LG0RD_1LE1RA_0LF---_1RG1LC_0RD0LE") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RC_0RG0LD_1RE1LA_0RF---_1LG1RC_0LD0RE")). check_mirror_id7_bec. solve_sbc7_vm 5000%N 3%nat A G F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;1;0;0] [0;1;0;1] [1;0;1;0] [0;1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11539_01 : ~halts (TM_from_str "1RB1RE_0LC1LC_1RA0RD_1LE1RF_0LF---_0RG0LA_0LC0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat F F A (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110101 d1=111111 d1a=11 *)
Lemma sbc7_11539_02 : ~halts (TM_from_str "1RB1RE_0LC1LC_1RC1LD_1RA0LB_1RD1RF_0RE0RG_0RC---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;1;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=2 d0=110101 d1=111111 d1a=11 *)
Lemma sbc7_11539_03 : ~halts (TM_from_str "1RB1RE_0LC1LC_1RC1LD_1RA0LB_1RD1RF_0RE0RG_1RA---") c0.
Proof. solve_sbc7_vm 5000%N 2%nat C E F (@nil Sym) (@nil Sym) [1;0;1] (@nil Sym) [1;1;0;1;0;1] [1;1;1;1;1;1] [1;0;1;1;0;1] [1;1] [1;0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11539_04 : ~halts (TM_from_str "1RB1RE_0LC1LC_1RD1LB_0RA0LE_0RF0LG_1RA0RD_---1RB") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11539_05 : ~halts (TM_from_str "1RB1RE_0LC1LC_1RD1LB_0RA0LE_0RF0RG_1RA0RD_0LB---") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11539_06 : ~halts (TM_from_str "1RB1RE_0LC1LC_1RD1LB_0RA0LG_0RF0LC_1RA0RD_---1LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11539_07 : ~halts (TM_from_str "1RB1RE_0LC1LC_1RD1LB_0RA1LG_0RF0LC_0LC0RD_---0RA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11539_08 : ~halts (TM_from_str "1RB1RE_0LC1LC_1RD1LB_0RA1RG_0RF---_1RC0RD_0LG0LD") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=1000 d1=1010 d1a=101 *)
Lemma sbc7_11539_09 : ~halts (TM_from_str "1RB1RE_0LC1LC_1RD1LB_0RA1RG_0RF---_1RC0RD_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C E D (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [1;0;0;0] [1;0;1;0] [0;1;0;1] [1;0;1] [0;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11539_10 : ~halts (TM_from_str "1RB1RE_0LC1LC_1RD1LB_0RA1RG_0RF---_1RC0RG_0RA0LG") c0.
Proof. solve_sbc7_vm 5000%N 5%nat B A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=4 d0=000110 d1=110110 d1a=11 *)
Lemma sbc7_11539_11 : ~halts (TM_from_str "1RB1RE_0LC1LC_1RD1LC_1RF0LE_0RF0LB_0RG---_1RA0RF") c0.
Proof. solve_sbc7_vm 5000%N 4%nat B F E (@nil Sym) (@nil Sym) [0;0;1] (@nil Sym) [0;0;0;1;1;0] [1;1;0;1;1;0] [0;0;1;0;0;1] [1;1] [1;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=3 d0=0001 d1=0101 d1a=01 *)
Lemma sbc7_11539_12 : ~halts (TM_from_str "1RB1RE_0LC1LC_1RG1LD_0LE---_0RF1LF_0LC0RG_0RA0LA") c0.
Proof. solve_sbc7_vm 5000%N 3%nat D A F (@nil Sym) (@nil Sym) [1;0] (@nil Sym) [0;0;0;1] [0;1;0;1] [1;0;1;0] [0;1] [0;1] 15000%N. Qed.

(* SBC7B mir=True T0=5000 bsz=4 qL=11 qR=00 d0=011010 d1=010010 d1a=- *)
Lemma sbc7_11539_13 : ~halts (TM_from_str "1RB1RE_0LC1LD_0RA1LB_0LF0LE_1RC0LG_---0LE_0RA1LD") c0.
Proof. apply (prove_bec7_mir _ (TM_from_str "1LB1LE_0RC1RD_0LA1RB_0RF0RE_1LC0RG_---0RE_0LA1RD")). check_mirror_id7_bec. solve_sbc7b_vm 5000%N 4%nat C G D [1;1] [0;0] [0;1;1] [0;0] [0;1;1;0;1;0] [0;1;0;0;1;0] [0;1;1;0;1;1] (@nil Sym) [1;1;0;1;0] 15000%N. Qed.

(* SBC7 mir=False T0=5000 bsz=5 d0=0010 d1=1010 d1a=1 *)
Lemma sbc7_11539_14 : ~halts (TM_from_str "1RB1RE_0LC1LD_1RD1LB_0RA---_0RF0LG_1RC0RD_---0LB") c0.
Proof. solve_sbc7_vm 5000%N 5%nat C D E (@nil Sym) (@nil Sym) [0;1] (@nil Sym) [0;0;1;0] [1;0;1;0] [0;1;0;1] [1] [1;0] 15000%N. Qed.
